module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Strong

/-! Reindex the same series of finite experiments, retaining its
entire hierarchy of coefficient bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Jet (Series Fields Laws Solvers forcing input following)
open Filter Finset Reference NonGaussian
open Meet.Green (discount discount_pos discount_near)
open Meet.Reading (positive Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects zero_decays)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s m N n k j p t : ℕ}
    {K : Channel (width m) A} {κ γ d r B e C₁ C₂ C₃ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}
    {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {L : ℕ → ℕ} {hν : IsFreeBoundaryState betaChi ν}
open Integrability (Strong)



variable {g : Filter ℕ} {a : ℕ → ℕ}

theorem pull_series (h : Series l R β hc hκ hq hh D hN hs u w r Y F)
    (ha : Tendsto a g l) :
    Series g (fun s => R (a s)) β hc hκ (q := fun s => q (a s))
      (S := fun s => S (a s)) (fun s => hq (a s)) (fun s => hh (a s)) D hN
      (fun s => hs (a s)) u (fun s => w (a s)) r (fun s => Y (a s)) (fun s => F (a s)) := by
  refine ⟨h.rate,fun s => h.built (a s),fun n => ?_⟩
  obtain ⟨j,t,hj,ht⟩ := h.stage n
  refine ⟨j,t,hj,fun k hk => ?_⟩
  obtain ⟨d,hd,e,he,ht⟩ := ht k hk
  refine ⟨d,hd,e,he,fun γ₀ hγ₀ => ?_⟩
  obtain ⟨γ,hγ,B,hB,C₁,h₁,C₂,h₂,C₃,h₃,ht⟩ := ht γ₀ hγ₀
  exact ⟨γ,hγ,B,hB,C₁,h₁,C₂,h₂,C₃,h₃,ha.eventually ht⟩

omit [Nonempty A] [NormedSpace ℝ X] in
theorem pull_strong {b : ℕ → ℕ} {V : Integrability.Rows A X S}
    (h : Strong l R b q V) (ha : Tendsto a g l) :
    Strong g (fun s => R (a s)) (fun s => b (a s)) (fun s => q (a s))
      (S := fun s => S (a s)) (fun s => V (a s)) := by
  obtain ⟨v,h⟩ := h
  refine ⟨v,fun t => ?_⟩
  obtain ⟨j,d,hj,h⟩ := h t
  refine ⟨j,d,hj,fun γ hγ => ?_⟩
  obtain ⟨C,hC,h⟩ := h γ hγ
  exact ⟨C,hC,ha.eventually h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
