module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Trial

/-! Apply the measured comparison twice to a single relay, first to bound its columns and then to pay the observed difference at the top. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band

open Filter Finset Network Critical
open Real (exp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {F : Flow.Frame κ}
    {K j k h i n : ℕ} {a δ P C : ℝ}
open TreeJet (late later_iff late_high)

variable {X : Type} [NormedAddCommGroup X] {l : Filter ℕ} {T : ℕ → ℕ}
    {Y : ℕ → X → X → Field κ} {M ε : ℝ}
variable {ρ γ σ c q : ℝ} {p : Field κ}

theorem Trial.dropped (h : Trial F p j i n k a ρ γ σ ε) (hc : Cut F K j i n) (ha : 0 < a) :
    Dropped p F K k a j i := by
  obtain ⟨Ω,I,Y,_,_,_,_,S,X,B,R,y,h₀,_⟩ := h
  exact hc.dropped ha h₀.ledger

theorem Trial.high (h : Trial F p j i n k a ρ γ σ ε) (ht : Cut F K j i n)
    (hp : Rate ρ γ σ (span F) c q) (hn : span F*j ≤ n) (hε : 0 ≤ ε) (hc : 4*ε ≤ c)
    (ha : 0 < a) (hC : peak p F K k a j ≤ C)
    (he : 2*(C+1)*level a j k ≤ exp (ε*j))
    (hr : 4*exp (-1*j) + (1+coefficient κ k q)*exp (-(c/2)*j) ≤ exp (-discount c*j))
    (hi : 4*i+1 ≤ j) (z : κ) :
    |p (j-1) i z k - p j i z k| ≤ exp (-discount c*j) := by
  obtain ⟨Ω,I,Y,_,_,_,_,S,X,B,R,y,h₀,h₁⟩ := h
  obtain ⟨W,hu,hv⟩ := h₁ hi z
  exact hu.price hp hn hε hc
    (fun _ _ hq b _ hh => ht.field ha hC he h₀.ledger hq b hh) hv hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end
