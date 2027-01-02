module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Column.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Era.Dilated.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Era.Dilated.Stage

/-! Retain the shared measured table and the cropped insertion at all directions, including the small radii where no arm is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Baseline Measured late table)
open Relay.Clock (Fund Budget)
open Relay.Layout (Context Readout)
open Relay.Relative (Certificate)
open PowerSeries (coeff)
open Real (exp)
open scoped Classical Topology

set_option maxRecDepth 6144
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N J j B n L L₀ Lmin n₀ D C l k s T : ℕ} {R ρ r : Spacing}
    {Λ : FieldLaw 2} {w : ℝ} {b : Book κ} [FiniteDimensional ℝ (low Λ b.base w)]
    {θ η A₀ C₀ b₀ ε G Z D₀ σ β H A₂ M ξ τ₀ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {p : Site} {a : Fund ν b D₀ A₀ C₀ b₀ B} {t : Budget a.u k l 2 σ}
    {e : OrthonormalBasis κ ℝ (low Λ b.base w)}

variable {K : Channel (width m) (A × Tag.Bits)}
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {ψ : RealTest} {g₀ : Tag.Gain} {hc : Meet.Mixing.Interior K}
    {γ : Group3 →* Equiv.Perm (A × Tag.Bits)} {q : ℕ → ℤ → Letters (A × Tag.Bits)}
    {lab : Fin 2 → A × Tag.Bits → ℝ}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word (A × Tag.Bits) (j^2) → Direction}
    {hbase : ∀ i t, Baseline U i t} {z : ℕ × ℕ}
    {α : Sensor (A × Tag.Bits) 0 L} {W : Sensor (A × Tag.Bits) 0 (combine m L)}
    {x : X}

theorem prepare
    (hs : Lag.Endcap.Domain.Sample (U := U) hν b e R B A₀ C₀ b₀ n₀ L₀
      ψ g₀ ξ τ₀ hc γ q θ η hbase z T α W)
    (ht : Schedule a t m N J G Z β H A₂ M)
    (hres : Relative.Resolution ν J N n₀ θ) (hD : TreeJet.Layout.budget m N ≤ D)
    (hJ : J = C*z.2) (hC : 1 ≤ C) (hT : J ≤ T) (hlarge : Lmin ≤ L)
    (hC₀ : 0 ≤ C₀) (hZ : 1 ≤ Z) (hz : Z ≤ D₀) (hG : 0 ≤ G) (hg : G ≤ D₀)
    (hβ : 0 < β) (hB : 1 < B) (hσ : 0 < σ) (hH : 0 ≤ H)
    (hco : TreeJet.Consistent U z.1 (-(z.2:ℤ)))
    (hj : z.2 ≤ J)
    (hv : ∀ hb : Baseline U z.1 (-(z.2:ℤ)), ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
      Column.Costs (table hb (Layout.domain m J) x) k
        (Potential.Posterior.crop (Nat.pow_le_pow_left hj 2) (V z.1 z.2 x y)) σ (1+a.u.l*H) (M+1))
    (he : ∀ x : X, ‖x‖ ≤ 1 → Epoch.Evidence K a.u D J k σ t.c A₂
      (table (hbase z.1 (-(z.2:ℤ))) (Layout.domain m J) x))
    (hm : ∀ x : X, ‖x‖ ≤ 1 →
      ∀ {n : ℕ} {p : Site} {r : Spacing} {F : Flow.Frame κ} {ε : ℝ}
        (h : Context K N J B n p R ρ F b ε r),
      (B:ℝ)^n ≤ R.val*width L → (J:ℝ)^(4*N+8) ≤ r.val → (B:ℝ)^n*r.val ≤ (width m:ℝ)^J →
      Marker.Chosen (Live.half a) hν h α
        (table (hbase z.1 (-(z.2:ℤ))) (Layout.domain m J) x)
        lab (U ∘ layer C) z.1 x k Z G β σ H A₂) :
    Nonempty (Ready (U := U) a t hν e R ρ ψ g₀ ξ τ₀ hc γ q θ η hbase lab V z C J T N D n₀ L₀ Lmin
      Z G β H A₂ M) := by
  refine ⟨⟨hJ,hT,hj,L,hlarge,α,W,hs,fun i hi => hs.first i (hi.trans hT),
    fun i hi => hs.second i (hi.trans hT),hres,ht,fun _ x => hs.measured _ x,fun _ => he,
    fun hb x hx y hy => (hv hb x hx y hy).1,?_⟩⟩
  intro hb x hx n p r F ε h hr hn
  obtain ⟨g,f₁,g₁,c,c₁,hrow,hL,hvol,hlo⟩ :=
    route (U := U) (a := a) (t := t) (x := x) (lab := lab) (C := C) hs ht hres hD hT h
      hC₀ hZ hz hG hg hβ hB hr hn (he x hx) (fun hL => hm x hx h hL hr hn)
  refine ⟨⟨g,f₁,g₁,c,c₁,hrow,hL,hvol,hlo,?_⟩⟩
  intro y hy
  have hE : (U ∘ layer C) (-(J:ℤ)) = U (-(z.2:ℤ)) := by
    rw [Function.comp_apply,hJ,exact_layer hC]
  exact Column.price (a := Live.half a) (t := t) (hj := ht.timely.1)
    hb (Nat.pow_le_pow_left hj 2) V x y hco hE c hrow hH hσ (he x hx).outer
    ht.permit hvol (hv hb x hx y hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate
end
