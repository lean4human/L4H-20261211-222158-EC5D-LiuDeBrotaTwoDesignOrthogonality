import Target

open Finset

private lemma ec5d_herm_trace_sq_le_sq_trace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (hH : A.IsHermitian) (hnn : ∀ i : Fin d, 0 ≤ hH.eigenvalues i) :
    (Matrix.trace (A * A)).re ≤ (Matrix.trace A).re ^ 2 := by
  let U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hA_eq : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have htrA : Matrix.trace A = ∑ i : Fin d, (hH.eigenvalues i : ℂ) := by
    have h1 : Matrix.trace A = Matrix.trace (U * D * star U) := congrArg Matrix.trace hA_eq
    rw [h1, Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul]
    simp [D, Matrix.trace_diagonal]
  have htrA2 : Matrix.trace (A * A) = ∑ i : Fin d, ((hH.eigenvalues i : ℂ) ^ 2) := by
    have hA2 : A * A = U * (D * D) * star U := by
      calc A * A
          = (U * D * star U) * (U * D * star U) := by nth_rw 1 [hA_eq]; nth_rw 1 [hA_eq]
        _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * D * 1 * D * star U := by rw [hU_mul]
        _ = U * (D * D) * star U := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    have h1 : Matrix.trace (A * A) = Matrix.trace (U * (D * D) * star U) :=
      congrArg Matrix.trace hA2
    rw [h1, Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul]
    simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]
  have hreA : (Matrix.trace A).re = ∑ i : Fin d, hH.eigenvalues i := by
    rw [htrA, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => by simp
  have hreA2 : (Matrix.trace (A * A)).re = ∑ i : Fin d, (hH.eigenvalues i) ^ 2 := by
    rw [htrA2, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => by norm_cast
  rw [hreA, hreA2, sq, Finset.sum_mul_sum]
  have hstep : ∀ i : Fin d, (hH.eigenvalues i) ^ 2 ≤
      ∑ j : Fin d, hH.eigenvalues i * hH.eigenvalues j := by
    intro i
    calc (hH.eigenvalues i) ^ 2
        = hH.eigenvalues i * hH.eigenvalues i := sq _
      _ ≤ ∑ j : Fin d, hH.eigenvalues i * hH.eigenvalues j :=
          Finset.single_le_sum (fun j _ => mul_nonneg (hnn i) (hnn j)) (Finset.mem_univ i)
  exact Finset.sum_le_sum fun i _ => hstep i

private lemma ec5d_normSq_X_eq {d n : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (hH : ∀ i, (A i).IsHermitian) :
    (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ k : Fin d,
      Complex.normSq (∑ i : Fin n, A i a c * A i b k)) =
    (∑ i : Fin n, ∑ j : Fin n, Complex.normSq (Matrix.trace (A i * A j))) := by
  have hreal : ∀ z : ℂ, Complex.normSq z = (z * star z).re := by
    intro z
    rw [Complex.normSq_apply]
    simp [Complex.mul_re]
  simp_rw [hreal]
  simp_rw [← Complex.re_sum]
  congr 1
  have hstar : ∀ j a c b k, star (A j a c * A j b k) = A j c a * A j k b := by
    intro j a c b k
    rw [star_mul']
    have h1 : star (A j a c) = A j c a := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hH j).eq c) a
    have h2 : star (A j b k) = A j k b := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hH j).eq k) b
    rw [h1, h2]
  have hLHS : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ k : Fin d,
      (∑ i : Fin n, A i a c * A i b k) * star (∑ j : Fin n, A j a c * A j b k)) =
    ∑ i : Fin n, ∑ j : Fin n,
      (∑ a : Fin d, ∑ c : Fin d, A i a c * A j c a) *
      (∑ b : Fin d, ∑ k : Fin d, A i b k * A j k b) := by
    simp_rw [star_sum, hstar, Finset.sum_mul_sum]
    have h1 : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ k : Fin d,
        ∑ i : Fin n, ∑ j : Fin n, A i a c * A i b k * (A j c a * A j k b)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ k : Fin d,
        (A i a c * A j c a) * (A i b k * A j k b) := by
      trans (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin d,
          A i a c * A i b k * (A j c a * A j k b))
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      trans (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n, ∑ j : Fin n, ∑ c : Fin d, ∑ k : Fin d,
          A i a c * A i b k * (A j c a * A j k b))
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      trans (∑ a : Fin d, ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin d, ∑ c : Fin d, ∑ k : Fin d,
          A i a c * A i b k * (A j c a * A j k b))
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun k _ => by ring
    exact h1
  rw [hLHS]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have htr : Matrix.trace (A i * A j) = ∑ a : Fin d, ∑ c : Fin d, A i a c * A j c a := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hconj : star (Matrix.trace (A i * A j)) = Matrix.trace (A i * A j) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (hH i).eq, (hH j).eq,
      Matrix.trace_mul_comm]
  rw [hconj, htr]

private lemma ec5d_sum_P_sq (d : ℕ) :
    (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ k : Fin d,
      ((((if a = c ∧ b = k then (1 : ℝ) else 0) +
         (if a = k ∧ b = c then (1 : ℝ) else 0)) / 2) ^ 2)) =
    (d : ℝ) * ((d : ℝ) + 1) / 2 := by
  have hexp : ∀ a b c k : Fin d,
      (((if a = c ∧ b = k then (1 : ℝ) else 0) +
        (if a = k ∧ b = c then (1 : ℝ) else 0)) / 2) ^ 2 =
      ((if a = c ∧ b = k then (1 : ℝ) else 0) +
       2 * (if a = c ∧ b = k ∧ a = k ∧ b = c then (1 : ℝ) else 0) +
       (if a = k ∧ b = c then (1 : ℝ) else 0)) / 4 := by
    intro a b c k
    set p : ℝ := if a = c ∧ b = k then 1 else 0
    set q : ℝ := if a = k ∧ b = c then 1 else 0
    have hp : p ^ 2 = p := by dsimp [p]; split_ifs <;> norm_num
    have hq : q ^ 2 = q := by dsimp [q]; split_ifs <;> norm_num
    have hpq : p * q = if a = c ∧ b = k ∧ a = k ∧ b = c then (1 : ℝ) else 0 := by
      dsimp [p, q]
      by_cases h1 : a = c ∧ b = k
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
        by_cases h2 : a = k ∧ b = c
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨h1.1, h1.2, h2.1, h2.2⟩)]
          norm_num
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
            ite_eq_right_of_eq_false _ _ (eq_false fun h => h2 ⟨h.2.2.1, h.2.2.2⟩)]
          norm_num
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul,
          ite_eq_right_of_eq_false _ _ (eq_false fun h => h1 ⟨h.1, h.2.1⟩)]
    calc ((p + q) / 2) ^ 2 = (p ^ 2 + 2 * (p * q) + q ^ 2) / 4 := by ring
      _ = (p + 2 * (if a = c ∧ b = k ∧ a = k ∧ b = c then (1 : ℝ) else 0) + q) / 4 := by
          rw [hp, hq, hpq]
  simp_rw [hexp, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  have s1 : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ k : Fin d,
      if a = c ∧ b = k then (1 : ℝ) else 0) = (d : ℝ) ^ 2 := by
    have : ∀ a b c : Fin d,
        (∑ k : Fin d, if a = c ∧ b = k then (1 : ℝ) else 0) = if a = c then 1 else 0 := by
      intro a b c; by_cases h : a = c <;> simp [h]
    simp_rw [this]; simp [sq]
  have s3 : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ k : Fin d,
      if a = k ∧ b = c then (1 : ℝ) else 0) = (d : ℝ) ^ 2 := by
    have : ∀ a b c : Fin d,
        (∑ k : Fin d, if a = k ∧ b = c then (1 : ℝ) else 0) = if b = c then 1 else 0 := by
      intro a b c; by_cases h : b = c <;> simp [h]
    simp_rw [this]; simp [sq]
  have s2 : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ k : Fin d,
      if a = c ∧ b = k ∧ a = k ∧ b = c then (1 : ℝ) else 0) = (d : ℝ) := by
    have hstep1 : ∀ a b c : Fin d,
        (∑ k : Fin d, if a = c ∧ b = k ∧ a = k ∧ b = c then (1 : ℝ) else 0) =
        if a = c ∧ b = a then 1 else 0 := by
      intro a b c
      by_cases h1 : a = c
      · subst h1
        by_cases h2 : b = a
        · subst h2
          simp
        · simp [h2]
      · simp [h1]
    simp_rw [hstep1]
    have hstep2 : ∀ a b : Fin d,
        (∑ c : Fin d, if a = c ∧ b = a then (1 : ℝ) else 0) = if b = a then 1 else 0 := by
      intro a b; by_cases h : b = a <;> simp [h]
    simp_rw [hstep2]
    simp
  rw [s1, s2, s3]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  intro d n hd _ Effect isPOVM isDesign orthogonality E hE_povm hE_design F hF_povm
  let _ : PartialOrder ℂ := Complex.partialOrder
  let _ : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  let _ : PartialOrder (Matrix (Fin d) (Fin d) ℂ) := Matrix.instPartialOrder
  let _ : StarOrderedRing (Matrix (Fin d) (Fin d) ℂ) := Matrix.instStarOrderedRing
  let _ : NonnegSpectrumClass ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.instNonnegSpectrumClass
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpsd_tr : ∀ (G : Matrix (Fin d) (Fin d) ℂ), G.PosSemidef →
      0 ≤ (Matrix.trace G).re ∧ (Matrix.trace G).im = 0 := by
    intro G hG
    have hdiag : ∀ i : Fin d, 0 ≤ (G i i).re ∧ (G i i).im = 0 := by
      intro i
      have h0 : (0 : ℂ) ≤ G i i := hG.diag_nonneg
      exact ⟨(RCLike.nonneg_iff.mp h0).1, (RCLike.nonneg_iff.mp h0).2⟩
    exact ⟨by simp only [Matrix.trace, Matrix.diag, Complex.re_sum]; exact Finset.sum_nonneg fun i _ => (hdiag i).1,
           by simp only [Matrix.trace, Matrix.diag, Complex.im_sum]; exact Finset.sum_eq_zero fun i _ => (hdiag i).2⟩
  have hortho_exp : ∀ (G : Fin n → Matrix (Fin d) (Fin d) ℂ),
      ((∀ i, (G i).PosSemidef) ∧ (∑ i, G i) = 1) →
      (∑ i : Fin n, ∑ j : Fin n,
        Complex.normSq (Matrix.trace (CFC.sqrt (G i) * CFC.sqrt (G j)) -
          (if i = j then (1 : ℂ) else 0))) =
      (∑ i : Fin n, ∑ j : Fin n,
        Complex.normSq (Matrix.trace (CFC.sqrt (G i) * CFC.sqrt (G j)))) -
        2 * (d : ℝ) + (n : ℝ) := by
    intro G hG
    have hsqrt_sq : ∀ i, CFC.sqrt (G i) * CFC.sqrt (G i) = G i := fun i =>
      CFC.sqrt_mul_sqrt_self (G i) (Matrix.nonneg_iff_posSemidef.mpr (hG.1 i))
    have hterm : ∀ i j : Fin n,
        Complex.normSq (Matrix.trace (CFC.sqrt (G i) * CFC.sqrt (G j)) -
          (if i = j then (1 : ℂ) else 0)) =
        Complex.normSq (Matrix.trace (CFC.sqrt (G i) * CFC.sqrt (G j))) -
          (if i = j then 2 * (Matrix.trace (G i)).re - 1 else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [ite_true, hsqrt_sq i]
        have him : (Matrix.trace (G i)).im = 0 := (hpsd_tr (G i) (hG.1 i)).2
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, him]
        ring
      · simp only [hij, ite_false, sub_zero]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum]
    have htr_sum : (∑ i : Fin n, (Matrix.trace (G i)).re) = (d : ℝ) := by
      have h1 : (∑ i : Fin n, Matrix.trace (G i)) = (d : ℂ) := by
        rw [← Matrix.trace_sum, hG.2, Matrix.trace_one, Fintype.card_fin]
      have h2 := congrArg Complex.re h1
      simpa [Complex.re_sum] using h2
    rw [htr_sum]
    ring
  change (∑ i : Fin n, ∑ j : Fin n,
      Complex.normSq (Matrix.trace (CFC.sqrt (E i) * CFC.sqrt (E j)) -
        (if i = j then (1 : ℂ) else 0))) ≤
    (∑ i : Fin n, ∑ j : Fin n,
      Complex.normSq (Matrix.trace (CFC.sqrt (F i) * CFC.sqrt (F j)) -
        (if i = j then (1 : ℂ) else 0)))
  rw [hortho_exp E hE_povm, hortho_exp F hF_povm]
  -- Step 1: Lower bound for F
  let AF : Fin n → Matrix (Fin d) (Fin d) ℂ := fun i => CFC.sqrt (F i)
  have hAF_psd : ∀ i, (AF i).PosSemidef := fun i =>
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (F i))
  have hAF_herm : ∀ i, (AF i).IsHermitian := fun i => (hAF_psd i).isHermitian
  have hAF_sq : ∀ i, AF i * AF i = F i := fun i =>
    CFC.sqrt_mul_sqrt_self (F i) (Matrix.nonneg_iff_posSemidef.mpr (hF_povm.1 i))
  have hF_lb : 2 * (d : ℝ) / ((d : ℝ) + 1) ≤
      ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (Matrix.trace (AF i * AF j)) := by
    rw [← ec5d_normSq_X_eq AF hAF_herm]
    let XF : Fin d × Fin d × Fin d × Fin d → ℝ := fun p =>
      (∑ i : Fin n, AF i p.1 p.2.2.1 * AF i p.2.1 p.2.2.2).re
    let P : Fin d × Fin d × Fin d × Fin d → ℝ := fun p =>
      ((if p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2 then (1 : ℝ) else 0) +
       (if p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1 then (1 : ℝ) else 0)) / 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d × Fin d × Fin d)) XF P
    have hP_sq : (∑ p : Fin d × Fin d × Fin d × Fin d, P p ^ 2) =
        (d : ℝ) * ((d : ℝ) + 1) / 2 := by
      simpa [P, Fintype.sum_prod_type] using ec5d_sum_P_sq d
    have hXF_le : (∑ p : Fin d × Fin d × Fin d × Fin d, XF p ^ 2) ≤
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ k : Fin d,
          Complex.normSq (∑ i : Fin n, AF i a c * AF i b k) := by
      simp only [Fintype.sum_prod_type, XF]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun k _ => ?_
      rw [Complex.normSq_apply]
      nlinarith
    have hdot : (d : ℝ) ≤ ∑ p : Fin d × Fin d × Fin d × Fin d, XF p * P p := by
      simp only [Fintype.sum_prod_type, XF, P]
      have hsplit : ∀ a b c k : Fin d,
          (∑ i : Fin n, AF i a c * AF i b k).re *
            (((if a = c ∧ b = k then (1 : ℝ) else 0) +
              (if a = k ∧ b = c then (1 : ℝ) else 0)) / 2) =
          ((if a = c ∧ b = k then (∑ i : Fin n, AF i a c * AF i b k).re else 0) +
           (if a = k ∧ b = c then (∑ i : Fin n, AF i a c * AF i b k).re else 0)) / 2 := by
        intro a b c k
        split_ifs <;> ring
      simp_rw [hsplit, ← Finset.sum_div, Finset.sum_add_distrib]
      have h1 : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ k : Fin d,
          if a = c ∧ b = k then (∑ i : Fin n, AF i a c * AF i b k).re else 0) =
          ∑ i : Fin n, (Matrix.trace (AF i)).re ^ 2 := by
        have hstep1 : ∀ a b c : Fin d,
            (∑ k : Fin d, if a = c ∧ b = k then (∑ i : Fin n, AF i a c * AF i b k).re else 0) =
            if a = c then (∑ i : Fin n, AF i a c * AF i b b).re else 0 := by
          intro a b c; by_cases h : a = c <;> simp [h]
        simp_rw [hstep1]
        have hstep2 : ∀ a b : Fin d,
            (∑ c : Fin d, if a = c then (∑ i : Fin n, AF i a c * AF i b b).re else 0) =
            (∑ i : Fin n, AF i a a * AF i b b).re := by
          intro a b; simp
        simp_rw [hstep2, Complex.re_sum]
        have hswap : (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n, (AF i a a * AF i b b).re) =
            ∑ i : Fin n, ∑ a : Fin d, ∑ b : Fin d, (AF i a a * AF i b b).re := by
          trans (∑ a : Fin d, ∑ i : Fin n, ∑ b : Fin d, (AF i a a * AF i b b).re)
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          · exact Finset.sum_comm
        rw [hswap]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hdiag_im : ∀ a : Fin d, (AF i a a).im = 0 := fun a => by
          have := congrArg Complex.im (congrFun (congrFun (hAF_herm i).eq a) a)
          simp [Matrix.conjTranspose_apply] at this
          linarith
        have hmul_re : ∀ a b : Fin d, (AF i a a * AF i b b).re = (AF i a a).re * (AF i b b).re := by
          intro a b; simp [Complex.mul_re, hdiag_im a, hdiag_im b]
        simp_rw [hmul_re, ← Finset.sum_mul_sum, sq, Matrix.trace, Matrix.diag, Complex.re_sum]
      have h2 : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ k : Fin d,
          if a = k ∧ b = c then (∑ i : Fin n, AF i a c * AF i b k).re else 0) = (d : ℝ) := by
        have hstep1 : ∀ a b c : Fin d,
            (∑ k : Fin d, if a = k ∧ b = c then (∑ i : Fin n, AF i a c * AF i b k).re else 0) =
            if b = c then (∑ i : Fin n, AF i a c * AF i b a).re else 0 := by
          intro a b c; by_cases h : b = c <;> simp [h]
        simp_rw [hstep1]
        have hstep2 : ∀ a b : Fin d,
            (∑ c : Fin d, if b = c then (∑ i : Fin n, AF i a c * AF i b a).re else 0) =
            (∑ i : Fin n, AF i a b * AF i b a).re := by
          intro a b; simp
        simp_rw [hstep2, ← Complex.re_sum]
        have hsum_eq : (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n, AF i a b * AF i b a) = (d : ℂ) := by
          have htr : (∑ i : Fin n, Matrix.trace (F i)) = (d : ℂ) := by
            rw [← Matrix.trace_sum, hF_povm.2, Matrix.trace_one, Fintype.card_fin]
          rw [← htr]
          simp_rw [← hAF_sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
          trans (∑ a : Fin d, ∑ i : Fin n, ∑ b : Fin d, AF i a b * AF i b a)
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          · exact Finset.sum_comm
        rw [hsum_eq]; simp
      rw [h1, h2]
      have hge : (d : ℝ) ≤ ∑ i : Fin n, (Matrix.trace (AF i)).re ^ 2 := by
        have htr_d : (d : ℝ) = ∑ i : Fin n, (Matrix.trace (F i)).re := by
          have htr : (∑ i : Fin n, Matrix.trace (F i)) = (d : ℂ) := by
            rw [← Matrix.trace_sum, hF_povm.2, Matrix.trace_one, Fintype.card_fin]
          have := congrArg Complex.re htr
          simpa [Complex.re_sum] using this.symm
        rw [htr_d]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← hAF_sq i]
        exact ec5d_herm_trace_sq_le_sq_trace (AF i) (hAF_herm i) (hAF_psd i).eigenvalues_nonneg
      linarith
    rw [hP_sq] at hcs
    have hsq : (d : ℝ) ^ 2 ≤ (∑ p : Fin d × Fin d × Fin d × Fin d, XF p * P p) ^ 2 := by
      nlinarith
    have hchain : (d : ℝ) ^ 2 ≤
        (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ k : Fin d,
          Complex.normSq (∑ i : Fin n, AF i a c * AF i b k)) *
        ((d : ℝ) * ((d : ℝ) + 1) / 2) := by
      have hpos : (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 1) / 2 := by positivity
      calc (d : ℝ) ^ 2
          ≤ (∑ p, XF p * P p) ^ 2 := hsq
        _ ≤ (∑ p, XF p ^ 2) * ((d : ℝ) * ((d : ℝ) + 1) / 2) := hcs
        _ ≤ (∑ a, ∑ b, ∑ c, ∑ k, Complex.normSq (∑ i, AF i a c * AF i b k)) *
            ((d : ℝ) * ((d : ℝ) + 1) / 2) := mul_le_mul_of_nonneg_right hXF_le hpos
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)]
    nlinarith
  -- Step 2: Exact value for E
  let AE : Fin n → Matrix (Fin d) (Fin d) ℂ := fun i => CFC.sqrt (E i)
  have hAE_psd : ∀ i, (AE i).PosSemidef := fun i =>
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (E i))
  have hAE_herm : ∀ i, (AE i).IsHermitian := fun i => (hAE_psd i).isHermitian
  have hE_eq : (∑ i : Fin n, ∑ j : Fin n, Complex.normSq (Matrix.trace (AE i * AE j))) =
      2 * (d : ℝ) / ((d : ℝ) + 1) := by
    rw [← ec5d_normSq_X_eq AE hAE_herm]
    have hAE_val : ∀ i : Fin n, ∀ a b c k : Fin d,
        AE i a c * AE i b k = E i a c * E i b k / Matrix.trace (E i) := by
      intro i a b c k
      rcases hE_design.1 i with ⟨hne, v, hv_norm, hE_entry⟩
      have htr_re_nn : 0 ≤ (Matrix.trace (E i)).re := (hpsd_tr (E i) (hE_povm.1 i)).1
      have htr_im : (Matrix.trace (E i)).im = 0 := (hpsd_tr (E i) (hE_povm.1 i)).2
      have htr_ne : Matrix.trace (E i) ≠ 0 := by
        intro h0
        apply hne
        ext x y
        rw [hE_entry x y, h0, zero_mul]
        rfl
      have htr_eq_ofReal : Matrix.trace (E i) = ((Matrix.trace (E i)).re : ℂ) :=
        Complex.ext rfl (by simp [htr_im])
      let B : Matrix (Fin d) (Fin d) ℂ :=
        (Real.sqrt (Matrix.trace (E i)).re : ℝ) • Matrix.vecMulVec v (star v)
      have hB_psd : B.PosSemidef :=
        (Matrix.posSemidef_vecMulVec_self_star v).smul (Real.sqrt_nonneg _)
      have hB_entry : ∀ x y : Fin d,
          B x y = (Real.sqrt (Matrix.trace (E i)).re : ℂ) * (v x * star (v y)) := by
        intro x y; simp [B, Matrix.vecMulVec_apply, Complex.real_smul]
      have hB_sq : B * B = E i := by
        ext x y
        rw [Matrix.mul_apply, hE_entry x y]
        simp_rw [hB_entry]
        have hsum_v : (∑ z : Fin d, star (v z) * v z) = 1 := by
          have : ∀ z : Fin d, star (v z) * v z = ((Complex.normSq (v z) : ℝ) : ℂ) := fun z => by
            apply Complex.ext
            · simp [Complex.normSq_apply]
            · simp; ring
          simp_rw [this, ← Complex.ofReal_sum, hv_norm, Complex.ofReal_one]
        have hcalc : (∑ z : Fin d,
            ((Real.sqrt (Matrix.trace (E i)).re : ℂ) * (v x * star (v z))) *
            ((Real.sqrt (Matrix.trace (E i)).re : ℂ) * (v z * star (v y)))) =
            ((Real.sqrt (Matrix.trace (E i)).re : ℂ) * (Real.sqrt (Matrix.trace (E i)).re : ℂ)) *
            (v x * star (v y)) * (∑ z : Fin d, star (v z) * v z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          ring
        rw [hcalc, hsum_v, mul_one]
        have hsq_rt : (Real.sqrt (Matrix.trace (E i)).re : ℂ) *
            (Real.sqrt (Matrix.trace (E i)).re : ℂ) = Matrix.trace (E i) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt htr_re_nn, ← htr_eq_ofReal]
        rw [hsq_rt]
      have hAE_eq_B : AE i = B := by
        have hB_nonneg : (0 : Matrix (Fin d) (Fin d) ℂ) ≤ B :=
          Matrix.nonneg_iff_posSemidef.mpr hB_psd
        have := CFC.sqrt_mul_self B hB_nonneg
        rw [hB_sq] at this
        exact this
      rw [hAE_eq_B, hB_entry a c, hB_entry b k, hE_entry a c, hE_entry b k]
      have hsq_rt : (Real.sqrt (Matrix.trace (E i)).re : ℂ) *
          (Real.sqrt (Matrix.trace (E i)).re : ℂ) = Matrix.trace (E i) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt htr_re_nn, ← htr_eq_ofReal]
      rw [eq_div_iff htr_ne]
      calc (Real.sqrt (Matrix.trace (E i)).re : ℂ) * (v a * star (v c)) *
            ((Real.sqrt (Matrix.trace (E i)).re : ℂ) * (v b * star (v k))) * Matrix.trace (E i)
          = ((Real.sqrt (Matrix.trace (E i)).re : ℂ) * (Real.sqrt (Matrix.trace (E i)).re : ℂ)) *
            Matrix.trace (E i) * (v a * star (v c)) * (v b * star (v k)) := by ring
        _ = Matrix.trace (E i) * (v a * star (v c)) * (Matrix.trace (E i) * (v b * star (v k))) := by
            rw [hsq_rt]; ring
    simp_rw [hAE_val]
    have hdes : ∀ a b c k : Fin d,
        Complex.normSq (∑ i : Fin n, E i a c * E i b k / Matrix.trace (E i)) =
        (2 / ((d : ℝ) + 1)) ^ 2 *
          (((if a = c ∧ b = k then (1 : ℝ) else 0) +
            (if a = k ∧ b = c then (1 : ℝ) else 0)) / 2) ^ 2 := by
      intro a b c k
      rw [hE_design.2 a b c k]
      have hcast : (((if a = c ∧ b = k then (1 : ℂ) else 0) +
            (if a = k ∧ b = c then (1 : ℂ) else 0)) / ((d : ℂ) + 1)) =
          (((((if a = c ∧ b = k then (1 : ℝ) else 0) +
            (if a = k ∧ b = c then (1 : ℝ) else 0)) / ((d : ℝ) + 1)) : ℝ) : ℂ) := by
        split_ifs <;> simp
      rw [hcast, Complex.normSq_ofReal]
      ring
    simp_rw [hdes, ← Finset.mul_sum]
    rw [ec5d_sum_P_sq d]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hd1]
  linarith
