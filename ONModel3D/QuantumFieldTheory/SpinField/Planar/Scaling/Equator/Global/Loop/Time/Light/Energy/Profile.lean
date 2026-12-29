module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Energy.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Clock

/-! # Positive physical times from a finite transfer family -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Energy

open Filter Complex Ultra
open scoped Topology InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    [∀ i, FiniteDimensional ℂ (E i)]
    (A : ∀ i, E i →L[ℂ] E i) (hp : ∀ i, (A i).IsPositive) (hn : ∀ i, ‖A i‖ ≤ 1)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i)

def profile (i : ι) : Diagonal (E i) (Fin (Module.finrank ℂ (E i))) :=
  (step (A i) (hp i) (hn i) (hr i) (pad_pos (hr i))).choose

theorem profile_bound (i : ι) : ∀ j, (profile A hp hn hr i).value j ≤ cap (r i) :=
  (step (A i) (hp i) (hn i) (hr i) (pad_pos (hr i))).choose_spec.2.1

def motion : Flow E := flow (profile A hp hn hr)

theorem motion_step (i : ι) :
    (motion A hp hn hr).T i (((r i)⁻¹:ℝ)*I) =
      (((1+pad (r i))⁻¹:ℝ) : ℂ) • (A i + (pad (r i):ℂ) • 1) :=
  (step (A i) (hp i) (hn i) (hr i) (pad_pos (hr i))).choose_spec.1

theorem motion_power {U : Ultrafilter ι} (hr' : Tendsto r U atTop)
    {t : ℝ} (ht : 0 < t) {X : operators E} (hx : ∀ i, X.val i = A i ^ ticks (r i) t) :
    (motion A hp hn hr).evolution U (t*I) = operator U X :=
  (motion A hp hn hr).evolution_power U hr (fun i => pad_pos (hr i))
    A hn (motion_step A hp hn hr) ht (m := fun i => ticks (r i) t)
      ((tick_limit ht).comp hr') ((pad_limit ht).comp hr') hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Energy
end
