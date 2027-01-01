module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Orbit

/-! Spatial signed permutations act without a color factor when the spin component is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}
    (y : Survey u o η)
    {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}

open QFTInfra.Foundation (Point Config)
open Mark (moment)
open Short.Free (Fields)
open Letter.Period.Separated (Quotient project)

variable {n : ℕ} {ξ : Fin r → ℝ} (c : Fin n → Fin 2)
    {x : Config 2 n} (d : Fin n → Spacing)

set_option maxHeartbeats 550000
set_option maxRecDepth 4096

open Recovery.Letter.Restart.Symmetry (point Group3)
open Short.Free (factor)
open Short.Free.Fields (acted)
variable {y}

theorem unit_factor (J : Type) [CommRing J] [Algebra ℝ J] (w : Family) (z : J) :
    factor J 1 w * z = z := by
  have hf : factor J 1 w = 1 := Finset.prod_eq_one fun i _ => map_one (algebraMap ℝ J)
  rw [hf,one_mul]

theorem Tracks.cube (h : y.Tracks ξ) (hc : u.seed.Cubic)
    (hx : Function.Injective x) (ρ : Recovery.Letter.Restart.Symmetry.Space) :
    y.kernel ξ n c (point ρ ∘ x) = y.kernel ξ n c x := by
  have hx' : Function.Injective (point ρ ∘ x) := (point ρ).injective.comp hx
  have he (M : ℕ) : moment (J := Letter.Period.Separated.Quotient a.drift M) (u.jet M) (raw c x) =
      moment (J := Letter.Period.Separated.Quotient a.drift M) (u.jet M) (raw c (point ρ ∘ x)) := by
    let J := Letter.Period.Separated.Quotient a.drift M
    have ha := u.acted_value (J := J) M (project a.drift M) hc (ρ,1) (raw c x)
    rw [unit_factor J] at ha
    rw [Fields.jet,Fields.read,Short.Free.functional_word,Short.Free.functional_word]
    exact ha
  have hp := h _ _ (show Mark.Interior (raw c x) from ⟨fun _ => rfl,hx⟩)
    (show Mark.Interior (raw c (point ρ ∘ x)) from ⟨fun _ => rfl,hx'⟩) he
  rw [y.standard_plain c hx,y.standard_plain c hx'] at hp
  exact hp.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
