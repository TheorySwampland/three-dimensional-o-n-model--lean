module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Cylinder.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Cylinder.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Read

/-! The detector is evaluated on the same upper slice as the
magnetic cylinder observations. Its coordinate identities hold on
every representative of the printed formal table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Cylinder

open Reference Module MvPowerSeries Network
open Network.Flow (Wide Family)
open Network.Flow.Slot (Mass)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open Magnetic.Germ (sample)
open scoped Classical

variable {κ A E : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r c : ℕ} {K : Channel c A} {b : Basis (Fin r) ℝ E}
    {P : Pattern A → MvPowerSeries (Fin r) ℝ} {q : Letters A}
    {G : Fin r → MvPowerSeries (Fin r) ℝ}
    {F : Network.Flow.Frame κ} {o : F.Tables} {η : Wide} {u : ℝ}
    {X : Family → MvPowerSeries (Fin r) ℝ}
    {a : StationaryCoordinates K b P q G}

def Sampled (a : StationaryCoordinates K b P q G) (o : F.Tables)
    (X : Family → MvPowerSeries (Fin r) ℝ) (η : Wide)
    (g : Pattern A → Table.Map F.Tone → ℝ) : Prop :=
  ∀ M (y : (Fin r → ℝ) → Table.Map F.Tone), AnalyticAt ℝ y 0 → y 0 = F.slice o η.width →
    (∀ t, sample a.drift M (fun z => y z t) = reduce a.drift M (Print.scaled F X η.val t)) →
    ∀ t, sample a.drift M (fun z => g t (y z)) = reduce a.drift M (subst a.inverse (P t))

theorem Sampled.track {g : Pattern A → Table.Map F.Tone → ℝ} (h : Sampled a o X η g)
    (hg : ∀ t, AnalyticAt ℝ (g t) (F.slice o η.width)) :
    AnalyticAt ℝ (coordinate a g) (F.slice o η.width) ∧
      Flow.Joint.Arc.Reads a.drift o X η (coordinate a g) := by
  refine ⟨coordinate_analytic a g hg,fun M y hy h₀ ht =>
    coordinate_sample a g M (fun t => ?_) hy (h M y hy h₀ ht)⟩
  rw [h₀]
  exact hg t

theorem detector (hA : 1 ≤ F.protect) (hp : 0 < u) (hu : u < 1/2)
    {U : Table.Map F.Tone → A → Mass F u}
    (hU : AnalyticAt ℝ U (F.slice o η.width))
    (h : Sampled a o X η (observation hA hp hu η o U)) :
    ∃ D, AnalyticAt ℝ D (F.slice o η.width) ∧ Flow.Joint.Arc.Reads a.drift o X η D := by
  obtain ⟨_,_,_,_,hg⟩ := geometric hA hp hu η o hU
  exact ⟨_,h.track (fun t => (hg t).analytic)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Cylinder
end
