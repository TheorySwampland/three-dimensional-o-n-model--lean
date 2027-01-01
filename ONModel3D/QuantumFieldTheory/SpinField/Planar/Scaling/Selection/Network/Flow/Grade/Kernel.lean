module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Baseline
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Limit

/-! Use the same convergent scalar readings at all real parameters. The value on collisions keeps the convention of the original kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Period.Separated (residue residue_project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "β" => (width m:ℝ)

namespace Survey

variable (y : Survey u o η) (M : ℕ)

local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "τ" => Mark.Trace.jet a.drift M
local notation "J" => Letter.Period.Separated.Quotient a.drift M

open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedKernel)
open QFTInfra.Foundation (Config)
open Stress (magneticExtension)
open Mark (word moment)
open Joint.Detect (tiny)

def raw {n : ℕ} (c : Fin n → Fin 2) (x : Config 2 n) : Family :=
  ⟨n,fun i => .inl (x i,Frame.unit.2,c i)⟩

def kernel (z : (Fin r → ℝ)) : Kernel 2 :=
  fun n c x => if Function.Injective x then moment (y.lifted z) (raw c x)
    else normalizedKernel Q n c x

theorem kernel_zero : y.kernel 0 = normalizedKernel Q := by
  funext n c x
  rw [kernel]
  split
  · rename_i h
    have hi : Mark.Interior (raw c x) := ⟨fun _ => rfl,h⟩
    have hm : Mark.word ℝ (raw c x) ∈ Mark.inside ℝ :=
      Submodule.subset_span ⟨_,hi,rfl⟩
    have he : moment (y.lifted 0) (raw c x) =
        moment (law (normalizedKernel Q) Δ) (raw c x) :=
      (y.base _ hm).trans ((law_agrees _ _ _ hm).symm)
    rw [he,law_word v.system.geometry.conformal hi]
    simp only [show ∀ i, ((raw c x).2 i).first = 1 from fun _ => rfl,
      Real.one_rpow,Finset.prod_const_one,one_mul]
    rfl
  rfl

theorem kernel_domain :
    ∀ᶠ z in 𝓝 0, ∀ n c x, AnalyticAt ℝ (fun s => y.kernel s n c x) z := by
  filter_upwards [y.physical.analytic] with z h n c x
  by_cases hx : Function.Injective x
  · simp only [kernel,ite_eq_left hx]
    exact h _
  simp only [kernel,ite_eq_right hx]
  exact analyticAt_const

theorem kernel_limit {I : Type*} {l : Filter I} {z : I → (Fin r → ℝ)} (hz : Tendsto z l (𝓝 0)) :
    Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.PointLimit l
      (y.kernel ∘ z) (normalizedKernel Q) := by
  intro n c x _
  have hm := (y.kernel_domain.self_of_nhds n c x).continuousAt.tendsto.comp hz
  rw [y.kernel_zero] at hm
  exact hm

theorem exponent_limit {I : Type*} {l : Filter I} {z : I → (Fin r → ℝ)} (hz : Tendsto z l (𝓝 0)) :
    Tendsto (y.exponent ∘ z) l (𝓝 Δ) := by
  simpa only [y.at_zero] using y.analytic_height.continuousAt.tendsto.comp hz

end Survey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
