module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat.Back
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Cone

/-! A bounded sequence projected from a finite slab first becomes
physical at a distant plane. Its projection error is weakly zero
under all physical heat steps. The decay at the distant plane then
gives strong convergence at any earlier fixed positive gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat

open Filter MeasureTheory StatisticalMechanics
open Selection.Threshold (Fiber)
open Detection.Positive.Cross (Frame Space)
open Detection.Positive.Cross.Plane (State embed heat evolve)
open Detection.Mixing (Approximable Projection Advances transition transition_bound
  transition_embed_pow)
open scoped Topology InnerProductSpace

variable {ι : Type*} {P : Fiber} {l : Filter ι} {U : Ultrafilter ι}
  {p q r n : ι → ℕ} {C : Frame P l} {V X Y : ι → Space} {B : ℝ} {x y : P.E}

def OnPlane (C : Frame P l) := ∀ i z, ∃ a, C.lift i z = embed a

def Preserves (C : Frame P l) (n : ι → ℕ) := ∀ z, ∃ w, Advances C C n z w

theorem after [l.NeBot] (hc : OnPlane C) (hv : ∀ᶠ i in l, ∃ a, V i = embed a)
    (hb : ∀ᶠ i in l, ‖V i‖ ≤ B) (hx : Projection C V x) (hp : Preserves C p)
    (ha : Approximable C (fun i => (transition^(p i)) (V i))) :
    Tendsto (fun i => ‖(transition^(p i)) (V i - C.lift i x)‖) l (𝓝 0) := by
  let R := fun i => V i - C.lift i x
  have hR : Projection C R 0 := by
    intro z
    simpa only [R,inner_sub_left,inner_zero_left,sub_self] using (hx z).sub (C.product x z)
  have hn : ∀ᶠ i in l, ‖R i‖ ≤ B + (‖x‖ + 1) := by
    filter_upwards [hb,(C.norm x).eventually_le_const (lt_add_one _)] with i hi hj
    exact (norm_sub_le ..).trans (add_le_add hi hj)
  have h₁ : Projection C (fun i => (transition^(p i)) (R i)) 0 := by
    intro z
    obtain ⟨w,hw⟩ := hp z
    have ht := Detection.Positive.Disk.Cone.evaluate hR hn hw
    rw [inner_zero_left] at ht ⊢
    refine ht.congr' ?_
    filter_upwards [hv] with i hi
    refine (power_pair ?_ (hc i z) _).symm
    obtain ⟨a,ha⟩ := hi
    obtain ⟨b,hb⟩ := hc i x
    exact ⟨a-b,by rw [map_sub,← ha,← hb]⟩
  have h₂ : Approximable C (fun i => (transition^(p i)) (R i)) := by
    intro ε hε
    obtain ⟨z,hz⟩ := ha _ (half_pos hε)
    obtain ⟨w,hw⟩ := hp x
    refine ⟨z-w,?_⟩
    filter_upwards [hz,Tendsto.eventually_le_const (half_pos hε) hw] with i hi hj
    simp only [R,map_sub]
    exact (dist_sub_sub_le _ _ _ _).trans ((add_le_add hi hj).trans_eq (add_halves ε))
  simpa only [R,map_zero,dist_zero_right] using h₁.strong h₂

variable [CompleteSpace P.E] {F : Frame P (U : Filter ι)}

theorem before (hc : OnPlane F) (hv : ∀ᶠ i in U, ∃ a, V i = embed a)
    (hB : 0 ≤ B) (hb : ∀ᶠ i in U, ‖V i‖ ≤ B) (hp : Preserves F p)
    (ha : Approximable F (fun i => (transition^(p i)) (V i)))
    (hq : Preserves F q) (k : ℕ) (h : ∀ᶠ i in U, p i ≤ 2^k * q i) :
    ∃ y, Tendsto (fun i => dist ((transition^(q i)) (V i)) (F.lift i y)) U (𝓝 0) := by
  obtain ⟨x,_,hx⟩ := Detection.Mixing.project F hB hb
  obtain ⟨y,hy⟩ := hq x
  let R := fun i => V i - F.lift i x
  have hR : ∀ᶠ i in U, ∃ a, R i = embed a := by
    filter_upwards [hv] with i hi
    obtain ⟨a,ha⟩ := hi
    obtain ⟨b,hb⟩ := hc i x
    exact ⟨a-b,by rw [map_sub,← ha,← hb]⟩
  have hn : ∀ᶠ i in U, ‖R i‖ ≤ B + (‖x‖ + 1) := by
    filter_upwards [hb,(F.norm x).eventually_le_const (lt_add_one _)] with i hi hj
    exact (norm_sub_le ..).trans (add_le_add hi hj)
  have he := (earlier hR hn k h (after hc hv hb hx hp ha)).add hy
  rw [zero_add] at he
  refine ⟨y,squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) he⟩
  rw [show R i = V i - F.lift i x from rfl,map_sub,← dist_eq_norm]
  exact dist_triangle ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat
end
