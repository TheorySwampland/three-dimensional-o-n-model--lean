module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Letter.Table

/-! Only the deterministic calibration error remains after this
step. The same scalar works for every readout, every site, all
testing volumes and every finite set of observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Draw

open MeasureTheory StatisticalMechanics Filter
open UniqueCFT.Report (Law)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open NonGaussian.Threshold (axial)
open Band.Tree (combine one)
open Letter (Sensor)
local notation "Ω" => SpinConfiguration 2

structure Near (ν : State) (a V ε t δ : ℝ) {D : Type} [Fintype D]
    {o : Site} {l : ℕ} (P : Sensor D o l) (H : Fin 2 → D → ℝ)
    (F : Fin 2 → Ω → ℝ) (u v : Site → ℝ) : Prop where
  radius : 1 ≤ l
  flat : Profile ν l a V u
  probe : Profile ν l a V v
  symmetry : VectorTest (box l) F
  mark : Marker P H F
  bound : (∫ σ, |F 0 σ - ε * Real.sin (t * magnetic (box l) v 0 σ)| ∂ν.toMeasure) ≤ δ

def Approximation (ν : State) (a V ε t δ lo hi : ℝ) : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] {T : (I → ℝ) → Law E}
    {L : ℝ}, Stable T L →
  ∀ W Z η : ℝ, 0 ≤ Z → 0 < η → ∀ᶠ m : ℕ in atTop,
    let b := width m
    ∀ {l : ℕ} {o : Site} {D : Type} [Fintype D] {P : Sensor D o l}
      {H : Fin 2 → D → ℝ} {F : Fin 2 → Ω → ℝ} {u v : Site → ℝ},
    Near ν a V ε t δ P H F u v →
    ∃ c ∈ Set.Icc lo hi, ∀ {z : ℝ} {w : I → Site → ℝ} {j : I → Fin 2}
      {Q : Sensor E o (combine m l)} {U : Finset Site},
      z^2 ≤ Z * (axial ν l / axial ν (b*l)) →
      (∀ d, ∀ k ∈ box m, |w d k| ≤ W/(b:ℝ)^3) →
      Fit T Q (predicted o l m u z w j c) U (η/2) →
      (one P m (step m H z w j T)).output.Close Q U η

variable {ν : State} {α C K A B a ε : ℝ}

theorem approximation (r : Rates ν K A B) (g : Growth ν α C) (ht : Current.BoundedTwist)
    (ha : 0 < a) (V : ℝ) (hε : 0 < ε) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
    ∃ δ lo hi : ℝ, 0 < δ ∧ 0 < lo ∧ lo ≤ hi ∧ Approximation ν a V ε t δ lo hi := by
  obtain ⟨t₀,h₀,hc⟩ := sampled r g ht ha V hε
  refine ⟨t₀,h₀,?_⟩
  intro t ht₀ ht₁
  obtain ⟨δ,lo,hi,hδ,hlo,hhi,h⟩ := hc t ht₀ ht₁
  refine ⟨δ,lo,hi,hδ,hlo,hhi,?_⟩
  intro I E _ _ T L hT W Z η hZ hη
  obtain ⟨ξ,hξ,hp⟩ := precision I hT.nonneg hη
  filter_upwards [h W Z ξ hZ hξ] with m hm
  intro b l o D _ P H F u v hP
  obtain ⟨c,hc,hm'⟩ := hm hP.radius hP.flat hP.probe hP.symmetry hP.mark hP.bound
  refine ⟨c,hc,?_⟩
  intro z w j Q U hz hw hf
  refine hT.close (continuous_predicted o l m u z w j c) hf hp ?_
  exact fun _ _ i hi d => hm' hz (coarse_reference o l m hi) (hw d) (j d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Draw
end
