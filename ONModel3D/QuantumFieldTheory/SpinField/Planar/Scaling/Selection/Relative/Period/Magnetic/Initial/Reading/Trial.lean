module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Reading.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Projected

/-! Lift the physical interval to a real trial in graph space.
Equivariance is only needed at the center, since the reference
background has vanishing magnetic coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Reading

open Network Network.Flow Critical
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Slot (Mass)
open Letter.Packet.Field (rebase)
open Letter.Packet.Field.Radial (System)
open Letter.Packet.Sensor (step)
open Reference (Reader)
open UniqueCFT.Report (Law)
open Speed.Depth.Chain.Lookup.Symmetry
open Interval.Leg (Cell)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] [Fintype κ]
    {F : Network.Flow.Frame κ} {u q Δ σ a r k δ : ℝ} {η : Wide}
    {Q : FieldLaw 2} {B m : ℕ} {ρ : Group3 →* Equiv.Perm A}
    {s : System Q Δ} {g : Layout F u q} {R : Report.Replacement F u Δ σ}
local notation "Λ" => (A × Tag.Bits)
local notation "ℓ" => (R.scalar (Tag.mark : Fin 2 → Λ → ℝ) R.base)

structure Start (g : Layout F u q) (η : Wide) (R : Report.Replacement F u Δ σ)
    (a r : ℝ) (V : ℝ → Reader Λ) where
  trial : Report.Trial (R.scalar (Tag.mark : Fin 2 → Λ → ℝ) R.base) a
  reads : ∀ y, |y-a| ≤ r → Represents g η Δ (trial.line y) (V y)
  fixed : ∀ y, |y-a| ≤ r → Mark.Orbit.project (Report.colors Tag.mark (trial.line y)) =
    Report.colors Tag.mark (trial.line y)

variable (C : Sheet η R g s B) {Y : A × Tag.Bits → Mass F u} {T : Reader (A × Tag.Bits)}
    {c : Spacing} {U V : ℝ → Reader (A × Tag.Bits)} {p : Law (A × Tag.Bits)}

include C in
theorem start (hr : Represents g η Δ Y (rebase Q c T))
    (hz : ∀ i, p.mean (Tag.mark i) = 0) (ha : 0 < a)
    (hU : Interval.Segment (bits ρ) T p a k δ r U)
    (hV : ∀ y, |y-a| ≤ r → Cell (bits ρ) (rebase Q c (U y)) ∧
      Interval.Leg.coefficient s (rebase Q c (U y)) = y) :
    ∃ H : Start g η R a r (fun y => rebase Q c (U y)),
      H.trial.base = Orbit.project (bits ρ) Y := by
  have h₀ := hV a (by simpa only [sub_self,abs_zero] using hU.positive.le)
  rw [hU.center] at h₀
  have he := (C.scalar (C.initial hr) h₀.1).trans h₀.2
  let Z := Orbit.project (bits ρ) Y
  refine ⟨⟨trial R η p Z hz ha he,?_,?_⟩,rfl⟩
  · intro y hy
    rw [trial_line]
    exact (Orbit.represented hr h₀.1.covariant).mix ((hU.affine y hy).rebased Q c)
  intro y _
  rw [trial_line,mix,map_add,map_smul,map_sub,colors_background hz,zero_add,sub_zero,
    map_smul]
  unfold Z
  rw [Orbit.colors_project,Mark.Orbit.idempotent]

variable (H : Start g η R a r V) (S : Report.Step F u Δ σ m (A × Tag.Bits) Θ)
    {K : Reference.Channel (width m) (A × Tag.Bits)}

include C in
theorem estimate (hr : 0 < r) (ho : S.op = R) (hw : S.η = η) (hR : 1 ≤ S.clearance)
    (hm : S.mark = Tag.mark) (hk : S.weights.Realizes K S.mark S.r)
    (ht : Interval.Estimate a r (fun y => Interval.Leg.coefficient s (Letter.Packet.Sensor.step Δ K (V y))))
    (hc : ∀ y, |y-a| ≤ r → Cell (bits ρ) (Letter.Packet.Sensor.step Δ K (V y))) :
    Interval.Estimate a r
      (fun y => ℓ (S.action (Orbit.project (bits ρ)) R.base (H.trial.line y))) := by
  have he (y : ℝ) (hy : |y-a| ≤ r) :
      ℓ (S.action (Orbit.project (bits ρ)) R.base (H.trial.line y)) =
        Interval.Leg.coefficient s (Letter.Packet.Sensor.step Δ K (V y)) := by
    have hh : Mark.Orbit.project (Report.colors S.mark (H.trial.line y)) =
        Report.colors S.mark (H.trial.line y) := by rw [hm]; exact H.fixed y hy
    have hh' := C.scalar (C.updated S ho hw hR hk hh (H.reads y hy)) (hc y hy)
    rw [ho] at hh'
    exact hh'
  constructor
  · rw [he a (by simpa only [sub_self,abs_zero] using hr.le)]
    exact ht.center
  intro y z hy hz
  rw [he y hy,he z hz]
  exact ht.pair y z hy hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Reading
end
