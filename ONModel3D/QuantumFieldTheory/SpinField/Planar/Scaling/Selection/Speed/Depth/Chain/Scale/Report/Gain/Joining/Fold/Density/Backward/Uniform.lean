module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Series

/-! Localize the marked reverse projection on the same window, with the same corrected potential and signed row as in the column equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward

open Filter Finset Reference MeasureTheory NonGaussian
open Actual
open Actual.Update.Power (Pair extract)
open Actual.Jet (point layers following Tame input Fields Laws Solvers)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Green (discount discount_pos)
open Potential.Posterior (Uniform Envelope)
open Potential.Center (corrected)
open Arm (Sampling)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)
    (h : Potential.Column l R β hc hκ hq hh D hN hs ξ Y F V T)
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Update.Ring.Step ν hc (q s i) (q s (i+1)) η)

local notation "Z₀" => corrected hκ hq F V
local notation "p" => (fun s i => positive (hq s i) hκ)
local notation "U" => (fun s (x : X) i => point hκ (hq s) (Y s x) (F s x) i)
local notation "W" => (fun s (x : X) i => point hκ (hq s) (Z₀ s x) (T s x) i)

include b h hr ht

theorem uniform (d k : ℕ) (hk : 0 < k) :
    Potential.Posterior.Uniform l R q (following q) k (fun s x i => node hc (p s i) (U s x i) (W s x i) d) := by
  let L (t : ℝ) := fun s x i => Potential.Posterior.coefficient hc (p s i)
    (mix (U s x i) (W s x i) t) (d+1)
  have hL (t : ℝ) : Potential.Posterior.Uniform l R q (following q) k (L t) := by
    let J (j) := input hκ hq Y F j + t • input hκ hq Z₀ T j
    exact Potential.Posterior.node (Z := J) hr ht p (fun s i => p s (i+1)) hk _
      (fun j _ => ((b.stage j).tame b.built).add ((Potential.Cell.tame_input b h j).scale t))
  have hh := Potential.Posterior.Uniform.sum (J := range (d+1+1))
    (F := fun i => Update.Power.weight (d+1) 1 i • L i) hk
    (fun i _ => (hL i).scale hk _)
  have he : (∑ i ∈ range (d+1+1), Update.Power.weight (d+1) 1 i • L i) =
      fun s x i => node hc (p s i) (U s x i) (W s x i) d := by
    funext s x i
    simp only [node,extract,L,Finset.sum_apply,Pi.smul_apply]
  rwa [he] at hh

set_option maxHeartbeats 1100000 in
theorem bounds (d k : ℕ) (hk : 0 < k) :
    ∃ r a P : ℕ, 2 ≤ r ∧ ∃ c > (0:ℝ), ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x : X, ‖x‖ ≤ 1 → ∀ i < 2*R s, ∀ {n N : ℕ} (hn : n ≤ N)
      {g : Word A n → WordJet.Direction} {D : ℝ}, 0 ≤ D → Potential.Posterior.Envelope (q s i) d r D g →
        Potential.Posterior.Envelope (q s (i+1)) d k (C*discount γ (i-R s)*(1+n)^a*D)
          (change hc (p s i) (U s x i) (W s x i) hn g) ∧
        ∀ {M : ℕ} (hm : n ≤ M) (hs : M ≤ N), P*(1+n) ≤ M →
          Potential.Posterior.Envelope (q s (i+1)) d k (C*discount γ (i-R s)*exp (-(c*M))*D)
            (change hc (p s i) (U s x i) (W s x i) hn g -
              Potential.Posterior.crop hs (change hc (p s i) (U s x i) (W s x i) hm g)) := by
  obtain ⟨r,a,P,hr',c,hc',hc⟩ := Potential.Posterior.collect (fun j => uniform b h hr ht j k hk) d
  refine ⟨r,a,P,hr',c,hc',fun γ hγ => ?_⟩
  obtain ⟨C,hC,hc⟩ := hc γ hγ
  refine ⟨((d:ℝ)+1)*C,by positivity,?_⟩
  filter_upwards [hc] with s he x hx i hi n N hn g D hD hg
  have hp := he x hx i hi
  constructor
  · simpa only [mul_assoc] using! envelope hk (mul_pos hC (discount_pos _ _)) hp hD hg hn
  intro M hm hs hM
  simpa only [mul_assoc] using! tail hk (mul_pos hC (discount_pos _ _)) hp hD hg hm hs hM

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward
end
