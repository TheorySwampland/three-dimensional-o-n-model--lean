module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Change.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Change.Perturb
import Mathlib.Tactic.Positivity

/-! One radius and one signed budget control all perturbations of the given pair of probes, independently of the varied column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change

open Filter Finset Real WordJet PowerSeries
open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable Margin)
open Contact (Words Initial Controlled Valid Realization fill wall form code)
open Cut.Wall (feeAt fee_ge_one)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {L j k : ℕ} {H K M ε δ c A E ρ a B W : ℝ}
    {r : Realization b t} {f g h : Words t → Direction}

structure Control (b : Book κ) (t : F.Tone) (ε : ℝ) (j k : ℕ)
    (f g : Words t → Direction) (A δ ρ a B W : ℝ) : Prop where
  radius : 1 ≤ a
  unit : 1 ≤ B
  scale : A ≤ B
  nonneg : 0 ≤ δ
  paid : (code b t).Paid (F.size t) (4*B) W
  total : a^k * (δ * exp (W*F.size t)) ≤ ρ
  slot : ∀ h : Words t → Direction, ∀ E ≥ (0:ℝ), Controlled t ε j k h A E →
    ∀ i, ∀ z ∈ (code b t).factors i,
      Rated (testNorm k a⁻¹) (B^Cut.length z) E δ
        (fill b t f z) (fill b t g z) (slots b t f h z) (slots b t g h z)

theorem control {K' : ℝ} (hw : (b.scheme (form t)).Bounded L H)
    (hK : 1 ≤ K) (hA : 1 ≤ A) (hK' : 2*K ≤ K') (ha : A ≤ K') (hM : 1 ≤ M)
    (hc : 0 ≤ c) (hd : 0 ≤ δ) (hδ : δ ≤ 1)
    (hfee : (c+δ) * feeAt κ L H K' ≤ 1)
    (hi : Initial b t ε j r f K c) (hf : Controlled t ε j k f K M)
    (hfg : ∀ w, Ready ε t j w → testNorm k 1 (f w-g w) ≤ δ)
    (hv : Valid b t ε j)
    (hp : (code b t).Paid (F.size t) (4 * cap κ L H K') W)
    (ht : (2*M * feeAt κ L H K')^k * (δ * exp (W * F.size t)) ≤ ρ) :
    Control b t ε j k f g A δ ρ (2*M * feeAt κ L H K') (cap κ L H K') W := by
  have hk := hA.trans ha
  have hm : 1 ≤ 2*M := one_le_mul_of_one_le_of_one_le (by norm_num) hM
  have hb : 2*K' ≤ cap κ L H K' := (le_max_left ..).trans (le_max_left ..)
  have hb' := ha.trans ((le_mul_of_one_le_left (zero_le_one.trans hk) (by norm_num : (1:ℝ) ≤ 2)).trans hb)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := perturb hK hK' hM hc hd hδ hi hf hfg
  refine ⟨one_le_mul_of_one_le_of_one_le hm (fee_ge_one L H hk),cap_one ..,hb',hd,hp,ht,?_⟩
  intro h E hE hh i z hz
  exact slot_bound hw hk hm hE hd (add_nonneg hc hd) hfee h₁ h₂ h₃ h₄ h₅
    (dominate (zero_le_one.trans hA) ha hh hE) z (hv i z hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change
end
