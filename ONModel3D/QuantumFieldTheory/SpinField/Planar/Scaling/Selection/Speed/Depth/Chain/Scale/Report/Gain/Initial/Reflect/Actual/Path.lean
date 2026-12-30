module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Actual.Sweep
import Mathlib.Tactic.Linarith

/-! A measured trajectory with the given repeated terminal rule supplies each translated mirror interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Actual

open Filter MeasureTheory Critical NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Selection.Network.Eliminate (sampleMesh sampleMesh_val)
open Selection.Network.Eliminate.Origin (Middle)
open Selection.Network.Height (Hidden)
open Selection.Letter.Packet.Field.Radial (System)
open Real (log exp)
open scoped Topology Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ C D b W q d : ℝ} {m L a k : ℕ} {R : Spacing} {U : Set (FieldLaw 2)}

open Reference Carrier Readout
open Reflect.Window (Lane Features atTime scale Admits)
open Shape (Physics Request Stock)
open Reflect.Source (Meter)
open Recovery.Layer.Band
open Recovery.Letter (Word Sensor)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet (PositiveScale)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {β : Group3 →* Equiv.Perm A} {K : Channel (width m) A} {hk : Meet.Mixing.Interior K}
    {P : Physics} {l l₀ : Filter ℕ} {w : ℕ → ℝ}
    {y u σ G η κ ε : ℝ} {h B t r₀ : ℕ} {s : Request P B y u ε}
    {z : ℕ → Letters A} {F : ℕ → ∀ r, Word A r → ℝ}
    {T : ∀ i, Sensor A 0 (Chain.radius m L i)}

/-- A path of physical sensors on an accepted portion of the actual chain. -/
structure Path (P : Physics) (β : Group3 →* Equiv.Perm A) (hk : Meet.Mixing.Interior K)
    (l₀ : Filter ℕ) (L : ℕ) (z : ℕ → Letters A)
    (T : ∀ i, Sensor A 0 (Chain.radius m L i)) (F : ℕ → ∀ r, Word A r → ℝ) where
  t : Meter
  κ : ℝ
  η : ℝ
  E : ℕ → Prop
  accept : ∀ᶠ i in l₀, E i
  seen : ∀ᶠ i in l₀, Reported P.ν (z i) (T i) κ η ∧ Spin.Covariant β (reader (T i)) ∧
    Homogeneous (z i) ∧ t.offers (z i) (F i)
  step : ∀ a k : ℕ, (∀ i, a ≤ i → i < a+(k+1) → E i) →
    (T (a+(k+1))).read = (Tree.iterate (Meet.Terminal.rule hk) (T a) k).output.read

theorem Path.lane (X : Path P β hk l₀ L z T F) (hm : 1 ≤ m)
    (hv : Intervals P.ν l₀ m L P.b P.W) (hw : PositiveScale l₀ w)
    (hr : Reserve l₀ w) (hl : l ≤ l₀) (ht : l₀ ≤ atTop) (t h : ℕ) :
    Nonempty (Lane P β hk l w h (fun n => Report.layers z (n+t))
      (fun n => Spin.Drive.spreadLayers F (n+t))) := by
  obtain ⟨δ,hδ,E,hE,hv⟩ := hv
  obtain ⟨D,hD,hsize⟩ := length hm
  have hw' : PositiveScale l w := ⟨hw.pos.filter_mono hl,hw.zero.mono_left hl⟩
  refine ⟨⟨X.t,fun n j => Readout.physical (T (Depth.move j (n+t))),?_⟩⟩
  intro σ hσ B y u ε s r₀ C hC G
  have hlate := ((radius_top hm L).eventually (eventually_ge_atTop r₀)).filter_mono ht
  let W := max C D
  have hW : 0 < W := hC.trans_le (le_max_left _ _)
  have he := sweep hw hr hl ht (X.seen.and (X.accept.and (hE.and hlate))) t h hW G
  have hx := Gain.radius hw' h G
  filter_upwards [he,hx.pos,hx.zero.eventually_le_const one_pos,
    (Opening.small hw' hσ.1 h G).eventually (Trace.close_to_zero hδ)]
      with x he hx hx' hd h' j hj
  let a := anchor t x j
  have hpos := zero_le_one.trans (Trace.log_large hx hx')
  have hC' := mul_le_mul_of_nonneg_right (show C ≤ W from le_max_left _ _) hpos
  have he' := he j (hj.trans hC')
  have h₀ := (he' 0 ((Nat.cast_zero (R := ℝ)).le.trans (mul_nonneg hW.le hpos))).1
  obtain ⟨⟨hp,hcov,hh,ho⟩,_,_,hℓ⟩ := h₀
  have hn : (h'.params.n:ℝ) ≤ (scale σ x)⁻¹ :=
    (le_add_of_nonneg_left zero_le_one).trans h'.rates.extent
  obtain ⟨k,hk',hwid⟩ := hsize _ h'.rates.pos h'.rates.small h'.params.n hn
  have hk₀ := Reflect.Window.scaled (x := x) hx hx' hσ hD.le (show D ≤ W from le_max_right _ _) hk'
  have hs : Wall.Scales P.ν (Chain.radius m L a) h'.params.n P.b (scale σ x) P.W :=
    hv hd.1 hd.2.le hn hwid (fun i hi => (he' _ ((Nat.cast_le.mpr hi).trans hk₀)).1.2.2.1)
  refine ⟨⟨.actual hp hcov hℓ hs,hh,hp.entries_pos,Tier.symmetric_reported P.free hp hcov,ho⟩,?_⟩
  intro k hk'
  obtain ⟨hnew,heq⟩ := he' (k+1) (hk'.trans hC')
  have hread := X.step a k (fun i h₁ h₂ => by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h₁
    exact (he' j ((Nat.cast_le.mpr (by omega : j ≤ k+1)).trans (hk'.trans hC'))).1.2.1)
  have hwidth : width (Chain.radius m L (a+(k+1))) =
      width (Chain.radius m L a)*width (Tree.extent m k) := by
    rw [Tree.width_extent]
    exact cell_mul m L a (k+1)
  change Readout.Link h'.params (Tree.power (Meet.Terminal.rule hk) k) (z a) (z (anchor t x (j+(k+1:ℕ))))
    (Readout.physical (T a)) (Readout.physical (T (anchor t x (j+(k+1:ℕ)))))
  rw [heq]
  exact .actual hp hnew.1.1 hread hwidth hs

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
