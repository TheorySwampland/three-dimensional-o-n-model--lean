module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Tuple
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Response

/-! One separated tuple of later marks without pads. The weak leg is paired directly with one of the
centres, so no site has to be good, and the radius of that centre turns the pairing into a response.
The price is one axial value at the separation scale instead of one amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Bridge Bridge.Arm Bridge.Occupation Relative.Weak Relative
open StatisticalMechanics.PhaseDiagram XY
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial betaChi_pos)
open Qualification (amplitude)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- A weak leg paired directly with the centres. -/
theorem source_plain (J : Relative.Weak.State) (X Y : List Site) (u t : Site) {B : ℝ}
    (hB : ∀ x ∈ X, J.read (Weak.source X Y x t) ≤ B) :
    J.read (Weak.source X Y u t) ≤ 2 * X.length * (B * (X.map fun x => J.pair u x).sum) := by
  have hn (x : Site) : 0 ≤ J.pair u x := J.nonneg _
  have h := J.plain (Weak.source X Y u t)⁻¹ u (t::(Y++Y)) (X++X) (by
    simp only [Weak.source,sq,labels_cons,Dipole.Label.labels_append]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div,ofMul_inv]
    abel)
  rw [J.inv] at h
  refine h.trans ((Dipole.Label.cut_bound (C := B * (X.map fun x => J.pair u x).sum) fun b T hT => ?_).trans_eq (by
    rw [List.length_append]; push_cast; ring))
  have hb : b ∈ X := by
    have := hT.mem_iff.mpr (List.mem_cons_self (a := b) (l := T))
    rcases List.mem_append.mp this with h | h <;> exact h
  have he : labels (t::(Y++Y)) / labels T = (Weak.source X Y b t)⁻¹ := by
    have hl := Dipole.Label.label_remove hT
    rw [Dipole.Label.labels_append] at hl
    rw [show labels T = labels X * labels X / evaluation b from eq_div_of_mul_eq' (by rw [hl]; exact mul_comm _ _)]
    simp only [Weak.source,sq,labels_cons,Dipole.Label.labels_append]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div,ofMul_inv]
    abel
  rw [he,J.inv]
  refine mul_le_mul (hB b hb) ?_ (hn b) ((J.nonneg _).trans (hB b hb))
  exact List.single_le_sum (fun s hs => by
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp hs
    exact hn x) _ (List.mem_map_of_mem hb)

/-- An odd separated tuple of later marks, without pads. -/
theorem plain_bound (hν : IsFreeBoundaryState betaChi ν) (m : ℕ) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧ ∀ {Λ : Finset Site} {r : ↥Λ → ℝ} (_ : (0:Site) ∈ Λ)
      {w : List ↥Λ} {t u : ↥Λ} {l : ℕ}, 0 ≤ r → r ≤ 1 → w.length = m → Odd m →
      Spaced (w.map Subtype.val) t.val (D*l) l →
      ∫ h, (w.map fun x => lapse r x h).prod ∂Marked.law (freeGraph betaChi_pos.le Λ) r u t ≤
        C * (72 * amplitude ν (l/4))^(m-1) * axial ν l *
          (w.map fun x => response (freeGraph betaChi_pos.le Λ) r u x).sum := by
  obtain ⟨D,C,hD,hC,-,hF⟩ := Relative.Weak.full hν m
  refine ⟨D,2*(m+1)*C,hD,by positivity,?_⟩
  intro Λ r h0 w t u l hr0 hr1 hw hm s
  set G := freeGraph betaChi_pos.le Λ
  have hV : 0 ≤ 72 * amplitude ν (l/4) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hg := Threshold.axial_nonneg hν l
  have hres (x : ↥Λ) : 0 ≤ response G r u x := response_nonneg ..
  have hsum : 0 ≤ (w.map fun x => response G r u x).sum := List.sum_nonneg fun y hy => by
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp hy
    exact hres x
  refine odd_lapse _ hr0 u t w (by rwa [hw]) (by positivity) fun X Y hp hb => ?_
  have hp' : (w.map Subtype.val).Perm (X.map Subtype.val ++ Y.map Subtype.val) := by
    rw [← List.map_append]; exact hp.map _
  have hlen : X.length + Y.length = m := by rw [← List.length_append,← hp.length_eq,hw]
  set B := C * (72 * amplitude ν (l/4))^(m-1) * axial ν l
  have hB : 0 ≤ B := by positivity
  have hJ := source_plain (state r h0) (X.map Subtype.val) (Y.map Subtype.val) u.val t.val (B := B)
    fun x hx => by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      refine (read_source_le hν hr1 h0 (fun z hz => ?_) y.property t.property).trans
        (hF.center hν (spaced_perm s hp') (by simpa using hlen) (by simpa using hb) le_rfl hx)
      rcases List.mem_append.mp hz with h | h <;>
      · obtain ⟨y,-,rfl⟩ := List.mem_map.mp h
        exact y.property
  rw [read_word h0,List.length_map,List.map_map] at hJ
  have hr (x : ↥Λ) : 0 ≤ r x := hr0 x
  have hr' (x : ↥Λ) : r x ≤ 1 := hr1 x
  have hprod : ∀ L : List ↥Λ, 0 ≤ (L.map r).prod ∧ ∀ x ∈ L, (L.map r).prod ≤ Real.sqrt (r x) := by
    intro L
    induction L with
    | nil => simp
    | cons z L ih =>
      have h₁ : (L.map r).prod ≤ 1 := by
        rcases L with _ | ⟨y,L⟩
        · simp
        · exact (ih.2 y List.mem_cons_self).trans (Real.sqrt_le_one.mpr (hr' y))
      rw [List.map_cons,List.prod_cons]
      refine ⟨mul_nonneg (hr z) ih.1,fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · have h₂ : r x ≤ Real.sqrt (r x) := Real.le_sqrt_of_sq_le (by nlinarith [hr x,hr' x])
        exact (mul_le_of_le_one_right (hr x) h₁).trans h₂
      · exact (mul_le_of_le_one_left ih.1 (hr' z)).trans (ih.2 x hx)
  have hX : ((X ++ Y).map r).prod * (Real.sqrt (r u) *
      (X.map fun x => (state r h0).pair u.val x.val).sum) ≤ (w.map fun x => response G r u x).sum := by
    have h₁ : (X.map fun x => response G r u x).sum ≤ (w.map fun x => response G r u x).sum := by
      rw [(hp.map _).sum_eq,List.map_append,List.sum_append]
      exact le_add_of_nonneg_right (List.sum_nonneg fun y hy => by
        obtain ⟨x,-,rfl⟩ := List.mem_map.mp hy
        exact hres x)
    refine le_trans ?_ h₁
    rw [← mul_assoc,← List.sum_map_mul_left]
    refine List.sum_le_sum fun x hx => ?_
    rw [response_state h0]
    have h₂ := (hprod (X++Y)).2 x (List.mem_append_left _ hx)
    have h₃ : 0 ≤ (state r h0).pair u.val x.val := (state r h0).nonneg _
    have h₄ := Real.sqrt_nonneg (r u)
    calc _ = Real.sqrt (r u) * ((X ++ Y).map r).prod * (state r h0).pair u.val x.val := by ring
      _ ≤ Real.sqrt (r u) * Real.sqrt (r x) * (state r h0).pair u.val x.val := by gcongr
  have ht1 : Real.sqrt (r t) ≤ 1 := Real.sqrt_le_one.mpr (hr1 t)
  have hu0 := Real.sqrt_nonneg (r u)
  have hP := (hprod (X++Y)).1
  have hXm : ((X.length:ℕ):ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (by omega : X.length ≤ m+1)
  have hS : 0 ≤ (X.map fun x => (state r h0).pair u.val x.val).sum := List.sum_nonneg fun y hy => by
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp hy
    exact (state r h0).nonneg _
  set F := XY.fourier G.charge (G.weaken r) ((labels X / labels Y)^2 / (evaluation u * evaluation t))
  have hF0 : 0 ≤ F := (state r h0).nonneg _ |>.trans_eq (read_word h0 X Y u t)
  have hJ' : F ≤ 2 * X.length * (B * (X.map fun x => (state r h0).pair u.val x.val).sum) := hJ
  calc Real.sqrt (r u) * Real.sqrt (r t) * ((X ++ Y).map r).prod * F
      ≤ Real.sqrt (r u) * 1 * ((X ++ Y).map r).prod *
          (2 * ((m:ℝ)+1) * (B * (X.map fun x => (state r h0).pair u.val x.val).sum)) := by
        have := hJ'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXm zero_le_two)
          (mul_nonneg hB hS))
        gcongr
    _ = 2 * ((m:ℝ)+1) * B * (((X ++ Y).map r).prod * (Real.sqrt (r u) *
          (X.map fun x => (state r h0).pair u.val x.val).sum)) := by ring
    _ ≤ 2 * ((m:ℝ)+1) * B * (w.map fun x => response G r u x).sum :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = _ := by simp only [B]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
