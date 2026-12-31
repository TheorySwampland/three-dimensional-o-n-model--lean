module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Symmetry
import Mathlib.Tactic.Positivity

/-! Extract a centered invariant state from exponentially localized
solutions on the moving laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference
open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Moment (size price)
open Meet.Restart.Layer (supported_regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Reverse (Test Row normAt lift)
open LocalTest (regular)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m k a n r : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {I : Type*} {l : Filter I} {p : I → Letters A} {s : I → ℕ}
    {U : Ultrafilter I} {C d : ℝ}

open Chain.Scale.Report.Gain.Carrier (Decays canon canon_hasSum layer_size)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows model_positive)
open Letter.Packet.Field (Model)
open Critical
open scoped RealInnerProductSpace
variable {Q : FieldLaw 2} {Δ : ℝ} (v : Model Q Δ m A)

open Chain.Scale.Report.Gain.Carrier.Contact (regular_budget canon_limit exists_follows)

variable {V : ∀ i, Hilbert (p i)}

theorem state (hp : Words U p v.q)
    (h₀ : ∀ i S x, 0 < entries (p i) S x)
    (hz : ∀ᶠ i in U, ⟪(Hilbert.tests (p i)).one,V i⟫ = 0)
    (hs : ∀ᶠ i in U, Update.Invariant v.U.letter (canon (h₀ i) (V i)))
    (hb : ∀ k, 2 ≤ k → ∃ d > (0:ℝ), ∃ C, ∀ᶠ i in U,
      Source.Bound (p i) k d C (V i)) :
    ∃ x : Axis.State v, Follows U p v.q V x.val.val := by
  have hh (k : ℕ) (hk' : 0 < k) : ∃ d > (0:ℝ), ∃ C, ∀ᶠ i in U,
      Decays (p i) (2*k) d C (canon (h₀ i) (V i)) := by
    obtain ⟨d,hd,C,hC⟩ := hb (k+1) (by omega)
    refine ⟨d/2,half_pos hd,Source.factor d*C,?_⟩
    filter_upwards [hC] with i hi
    exact (hi.canonical (h₀ i) (by omega) hd).mono (by omega) le_rfl le_rfl
  choose! d hd D hD using hh
  obtain ⟨W,hW⟩ := exists_follows h₀ (model_positive v) hp (k := 1) le_rfl
    (hd 1 one_pos) (hD 1 one_pos)
  have hlim (k : ℕ) (hk' : 0 < k) :
      Decays v.q (2*k) (d k) (D k) (canon (model_positive v) W) :=
    canon_limit h₀ (model_positive v) hp hW (by omega) (hD k hk')
  have hw : W ∈ regular v.fixed := regular_budget v (d := d) (D := D)
    fun k hk' => ⟨hd k hk',hlim k hk'⟩
  exact ⟨⟨⟨W,hw⟩,symmetric v hp h₀ (x := ⟨W,hw⟩) hW hz hs
    (hd 1 one_pos) (hlim 1 one_pos)⟩,hW⟩

theorem state_size [l.NeBot] (hp : Words l p v.q)
    (h₀ : ∀ i S x, 0 < entries (p i) S x)
    {x : Axis.State v} (hx : Follows l p v.q V x.val.val) (hk' : 2 ≤ k) (hd : 0 < d)
    (hb : ∀ᶠ i in l, Source.Bound (p i) k d C (V i)) :
    Decays v.q k (d/2) (Source.factor d*C) (canon (model_positive v) x.val.val) := by
  refine canon_limit h₀ (model_positive v) hp hx (by omega) ?_
  filter_upwards [hb] with i hi
  exact (hi.canonical (h₀ i) (by omega) hd).mono (by omega) le_rfl le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
