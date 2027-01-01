module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Channel

/-! Encode the two exterior copies as disjoint sites in one positive
trial. The two kernels use private randomness over one common field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open MeasureTheory StatisticalMechanics Critical Filter
open Planar.Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Joining.Experiment.Reading (shrink)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Translation.Placement (install Outer margin)
open Meet.Restart (Tight)
open Planar.Recovery.Smooth.Exterior (information)
open Equator.Rigid (normalizedLaw)
open Translation (Tilt)

variable {A : Type} [Fintype A] {m n R N r : ℕ} {v : Site} {Δ τ : ℝ}
    {Y : Reader (Word A m)} {μ : FieldLaw 2} {Z : Finset Site}


variable (U : Sensor (Probe → ℝ) (Word A m)) (e : Bool × Site ↪ Site)

def doubled : Bool × Site ↪ Site where
  toFun a k := 2*a.2 k + if a.1 then 1 else 0
  inj' := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    have he := congrFun h 0
    cases b <;> cases c <;> simp at he h ⊢
    all_goals first | omega | funext k; have := congrFun h k; omega

def both (Δ : ℝ) : Sensor (Field 2) (Word A m) where
  read ω i := U.read (Reflection.read (if (Function.invFun e i).1 then reflectedAt Δ else direct) ω)
    (Function.invFun e i).2
  measurable i a := (U.measurable (Function.invFun e i).2 a).comp (Reflection.measurable_read _)

theorem both_at (ω : Field 2) (b : Bool) (i : Site) :
    (both U e Δ).read ω (e (b,i)) =
      U.read (Reflection.read (if b then reflectedAt Δ else direct) ω) i := by
  simp only [both,Function.leftInverse_invFun e.injective (b,i)]

def copyZone (Z : Finset Site) := ((univ : Finset Bool) ×ˢ Z).map e

variable [MeasurableSpace A] [MeasurableSingletonClass A] (T : Tilt (Word A m))

def two (μ : FieldLaw 2) (Δ : ℝ) (Z : Finset Site) : Tilt (Word A m) where
  base := (both U e Δ).draw μ
  zone := copyZone e Z
  u i a := if i ∈ copyZone e Z then T.u (Function.invFun e i).2 a else 0
  off i hi _ _ := by rw [ite_eq_right hi]; rfl
  zero i a := by split; exact T.zero _ _; rfl
  analytic i a := by split; exact T.analytic _ _; exact analyticAt_const
  real i a := by split; exact T.real _ _; exact Eventually.of_forall fun _ => rfl

theorem two_at (b : Bool) {i : Site} (hi : i ∈ Z) (a : Word A m) :
    (two U e T μ Δ Z).u (e (b,i)) a = T.u i a := by
  have hh : e (b,i) ∈ copyZone e Z :=
    mem_map.mpr ⟨(b,i),mem_product.mpr ⟨mem_univ _,hi⟩,rfl⟩
  simp only [two,ite_eq_left hh,Function.leftInverse_invFun e.injective (b,i)]

theorem two_positive (h : Translation.Positive T τ) (hs : Z ⊆ T.zone) :
    Translation.Positive (two U e T μ Δ Z) τ := by
  intro i hi a
  obtain ⟨⟨b,j⟩,hj,rfl⟩ := mem_map.mp hi
  have hz := (mem_product.mp hj).2
  rw [two_at _ _ _ b hz]
  exact h j (hs hz) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
