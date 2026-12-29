module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Layer.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Label
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Plain

/-! The last distance layer requires no intact dipole. Its cost
retains one actual response of the incoming endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Layer

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Occupation Bridge.Chain
open Relative.Weak
open StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Threshold (axial boxDensity)
open Qualification (amplitude)
open NearLeg (width)
open scoped ENNReal Classical




open Adaptive (source_plain lapse odd_lapse spaced_perm weakPrice weakPrice_nonneg weakPrice_perm_le padUnit tupleCost)
theorem plain_of (θ : Length.Band) {m : ℕ} {Λ : Finset Site} {r : ↥Λ → ℝ} (h0 : (0:Site) ∈ Λ) {w : List ↥Λ} {t u : ↥Λ}
    {B : ℝ} (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hw : w.length = m) (hm : Odd m)
    (h : ∀ X Y : List ↥Λ, w.Perm (X++Y) → X.length = Y.length+1 → ∀ x ∈ X, Real.sqrt (r t) *
      (Mark.state θ r h0).read (Relative.Weak.source (X.map Subtype.val) (Y.map Subtype.val) x.val t.val) ≤ B) :
    ∫ h, (w.map fun x => lapse r x h).prod ∂Marked.law (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u t ≤
      2 * ((m:ℝ)+1) * B * (w.map fun x => response (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u x).sum := by
  set G := freeGraph (Length.Newton.Contact.nonneg θ) Λ
  have hres (x : ↥Λ) : 0 ≤ response G r u x := response_nonneg ..
  have hsum : 0 ≤ (w.map fun x => response G r u x).sum := List.sum_nonneg fun y hy => by
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp hy
    exact hres x
  refine odd_lapse _ hr0 u t w (by rwa [hw]) (by positivity) fun X Y hp hb => ?_
  have hlen : X.length + Y.length = m := by rw [← List.length_append,← hp.length_eq,hw]
  have ht0 := Real.sqrt_nonneg (r t)
  have hJ := source_plain (Mark.state θ r h0) (X.map Subtype.val) (Y.map Subtype.val) u.val t.val ht0 (B := B)
    fun x hx => by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact h X Y hp hb y hy
  rw [Mark.read_word θ h0,List.length_map,List.map_map] at hJ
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
      (X.map fun x => (Mark.state θ r h0).pair u.val x.val).sum) ≤ (w.map fun x => response G r u x).sum := by
    have h₁ : (X.map fun x => response G r u x).sum ≤ (w.map fun x => response G r u x).sum := by
      rw [(hp.map _).sum_eq,List.map_append,List.sum_append]
      exact le_add_of_nonneg_right (List.sum_nonneg fun y hy => by
        obtain ⟨x,-,rfl⟩ := List.mem_map.mp hy
        exact hres x)
    refine le_trans ?_ h₁
    rw [← mul_assoc,← List.sum_map_mul_left]
    refine List.sum_le_sum fun x hx => ?_
    rw [response_state θ h0]
    have h₂ := (hprod (X++Y)).2 x (List.mem_append_left _ hx)
    have h₃ : 0 ≤ (Mark.state θ r h0).pair u.val x.val := (Mark.state θ r h0).nonneg _
    have h₄ := Real.sqrt_nonneg (r u)
    calc _ = Real.sqrt (r u) * ((X ++ Y).map r).prod * (Mark.state θ r h0).pair u.val x.val := by ring
      _ ≤ Real.sqrt (r u) * Real.sqrt (r x) * (Mark.state θ r h0).pair u.val x.val := by gcongr
  have hu0 := Real.sqrt_nonneg (r u)
  have hP := (hprod (X++Y)).1
  have hXm : ((X.length:ℕ):ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (by omega : X.length ≤ m+1)
  have hS : 0 ≤ (X.map fun x => (Mark.state θ r h0).pair u.val x.val).sum := List.sum_nonneg fun y hy => by
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp hy
    exact (Mark.state θ r h0).nonneg _
  set F := XY.fourier G.charge (G.weaken r) ((labels X / labels Y)^2 / (evaluation u * evaluation t))
  have hJ' : Real.sqrt (r t) * F ≤
      2 * X.length * (B * (X.map fun x => (Mark.state θ r h0).pair u.val x.val).sum) := hJ
  calc Real.sqrt (r u) * Real.sqrt (r t) * ((X ++ Y).map r).prod * F
      = Real.sqrt (r u) * ((X ++ Y).map r).prod * (Real.sqrt (r t) * F) := by ring
    _ ≤ Real.sqrt (r u) * ((X ++ Y).map r).prod *
          (2 * ((m:ℝ)+1) * (B * (X.map fun x => (Mark.state θ r h0).pair u.val x.val).sum)) :=
        mul_le_mul_of_nonneg_left (hJ'.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hXm zero_le_two) (mul_nonneg hB hS))) (mul_nonneg hu0 hP)
    _ = 2 * ((m:ℝ)+1) * B * (((X ++ Y).map r).prod * (Real.sqrt (r u) *
          (X.map fun x => (Mark.state θ r h0).pair u.val x.val).sum)) := by ring
    _ ≤ 2 * ((m:ℝ)+1) * B * (w.map fun x => response G r u x).sum :=
        mul_le_mul_of_nonneg_left hX (by positivity)

/-- An odd separated tuple of later marks, without pads. -/
theorem plain_bound (m : ℕ) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧ ∀ θ : Length.Band, ∀ {Λ : Finset Site} {r : ↥Λ → ℝ} (_ : (0:Site) ∈ Λ)
      {w : List ↥Λ} {t u : ↥Λ} {l : ℕ}, 0 ≤ r → r ≤ 1 → w.length = m → Odd m →
      Spaced (w.map Subtype.val) t.val (D*l) l →
      ∫ h, (w.map fun x => lapse r x h).prod ∂Marked.law (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u t ≤
        C * (72 * amplitude (XY.freeState θ) (l/4))^(m-1) * axial (XY.freeState θ) l *
          (w.map fun x => response (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u x).sum := by
  obtain ⟨D,C,hD,hC,hF⟩ := Mark.Label.full m
  refine ⟨D,2*(m+1)*C,hD,by positivity,?_⟩
  intro θ Λ r h0 w t u l hr0 hr1 hw hm s
  have hV : 0 ≤ 72 * amplitude (XY.freeState θ) (l/4) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hg := (Length.Return.Active.band θ).axial_nonneg l
  refine (plain_of θ h0 (B := C * (72 * amplitude (XY.freeState θ) (l/4))^(m-1) * axial (XY.freeState θ) l) (by positivity) hr0 hr1 hw hm
    fun X Y hp hb x hx => ?_).trans_eq (by ring)
  have hp' : (w.map Subtype.val).Perm (X.map Subtype.val ++ Y.map Subtype.val) := by
    rw [← List.map_append]; exact hp.map _
  have hlen : X.length + Y.length = m := by rw [← List.length_append,← hp.length_eq,hw]
  refine (mul_le_of_le_one_left ((Mark.state θ r h0).nonneg _) (Real.sqrt_le_one.mpr (hr1 t))).trans ?_
  refine (read_source_le θ hr1 h0 (fun z hz => ?_) x.property t.property).trans
    (Mark.Label.center (hF (Length.Return.Active.band θ)).2 (Length.Return.Active.band θ) (spaced_perm s hp') (by simpa using hlen) (by simpa using hb) le_rfl
      (List.mem_map_of_mem hx))
  rcases List.mem_append.mp hz with h | h <;>
  · obtain ⟨y,-,rfl⟩ := List.mem_map.mp h
    exact y.property
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Layer
end
