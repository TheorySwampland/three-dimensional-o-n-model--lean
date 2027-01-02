module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Source

/-! Take the complete compensated sequence from a measured clock table by one bounded linear pullback. The domain is discrete, including the time variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide)
open WordJet (Direction)
open PowerSeries (coeff)
open scoped Topology Classical

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q]
    {F : Frame κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}
    {ρ σ : ℝ}

variable {J : ℕ → ℝ} {g : Q → ℤ} {u : Q → ℝ}
    {K : Table.Map F.Tone → Q → ℝ} {T : ℕ → ℕ → X → Q → Direction}

variable [Countable P] [DiscreteMeasurableSpace P]

theorem Source.transfer (h : Source l w v q g u K T) (hw : PositiveScale l w)
    (hu : ∀ b, 0 < u b)
    (f : Index P → Q) (m : P × ℕ → ℝ)
    (hd : Delay (fun a p j => g (f (a,p,j))))
    {C : ℝ} (hC : 0 ≤ C) (hm : ∀ b, |m b.2| ≤ C * u (f b))
    (W : Table.Map F.Tone → Table.Map (P × ℕ))
    (he : ∀ z a p j, W z (p,j) = m (p,j) * K z (f (a,p,j))) :
    Record l w v q W (fun s n x a p j => PowerSeries.C (m (p,j)) * T s n x (f (a,p,j))) := by
  intro ρ σ hρ hσ
  obtain ⟨ξ,hξ,c,hc,hp⟩ := hd.price hρ hσ
  obtain ⟨A,Z,Z₀,hA,hZ,hmod,hr,hs⟩ := h hξ
  let L := Flow.pullback f .of_discrete (select f g u m ρ σ ξ) .of_discrete
    (mul_nonneg hc hC) (select_cost f g m hξ.1 hu hc hm hρ.1 hσ.1 hp)
  have hl (x : Table.Map Q) (b : Index P) :
      L x b = select f g u m ρ σ ξ b * x (f b) := rfl
  refine ⟨_,_,bounded_linear L hA,writes (linear L hZ) ?_,read_modulo L hw hmod,?_⟩
  · intro z
    refine Table.ext fun ⟨a,p,j⟩ => ?_
    rw [hl,hr,select_cancel hξ.1 hu,lift_apply,he z a p j]
  intro B
  obtain ⟨D,hD⟩ := hd.windowed hw B
  filter_upwards [hD,hs D] with s hb hs' n i hi x a p j ha hj
  change L (A s i (fun _ => x)) (a,p,j) = _
  rw [hl]
  refine (congrArg (select f g u m ρ σ ξ (a,p,j) * ·)
    (hs' n i hi x _ (hb a p j ha hj))).trans ?_
  rw [select_cancel hξ.1 hu,PowerSeries.coeff_C_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line
end
