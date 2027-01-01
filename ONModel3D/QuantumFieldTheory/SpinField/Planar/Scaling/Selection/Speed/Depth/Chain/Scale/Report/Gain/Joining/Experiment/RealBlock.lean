module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.ExactBlock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Spatial.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.ExactColumn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.BranchColor

/-! Retain the stationary solution chosen by the actual observation and use its invariant menu to rebuild the compensated arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Acceleration.Start.Local (Coefficients PeriodReadout)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Critical
open scoped Classical Topology

namespace Bare.Rooted.Stable

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Period.Magnetic.Report (Step Replacement)
open Letter.Period.Magnetic.Initial
open Speed.Depth.Chain.Lookup.Symmetry

variable {A : Type} [Fintype A] {m a j i k ℓ n M : ℕ} {H δ C T σ D ε P₁ : ℝ}


open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (bits)
open Letter.Packet.Field.Symmetry (Compatible)
open Experiment
variable [Nonempty A] {ρ : Group3 →* Equiv.Perm A} {l₀ b₀ cost : ℝ}
    {Y : A × Tag.Bits → Mass X.F u} {hε : 0 < ε} {hT : 0 < T}
    {K : Reference.Channel (width m) (A × Tag.Bits)} {hi : Meet.Mixing.Interior K}
    {g : Cluster.Scheme X.F u (scale X.F ℓ).val H δ m a}
    {j₀ i₀ : ℕ} {C₀ D₀ cost₀ : ℝ}

local notation "W" => A × Tag.Bits
local notation "R₀" => X.F.ratio.val

theorem exact_block (he : η.val ≤ μ.val) (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10)
    (hd : 3 ≤ d) (hs : Δ+2*σ ≤ 3) (hg : Supply.Gap σ Q Δ d) (hk : 0 < k)
    (a₀ : ℝ) (hb : 1 < b₀) (htest : Price.Tested Q Δ σ m)
    (hK : Compatible (bits ρ) K) (hl : 0 < a+n) (hB : R₀^(a+n) = (width m:ℝ))
    (hdepth : i < a+n+ℓ)
    (w : Lag.Collar X.F u (scale X.F ℓ).val ((scale X.F ℓ).val*δ/10) a)
    (hD : Euclidean.BlockDepth (X.atWidth μ (hw.le.trans hθ)) w M m n C P₁ D) :
    let X₀ := X.atWidth μ (hw.le.trans hθ)
    let V := X₀.atWidth θ hθ
    let R := V.replacement hg sp k
    let Z := Letter.Period.Magnetic.Recovery.Local.Start.initial V.h X₀.c a₀ Δ
    (∀ (U : W → Mass X.F u) (hy : ‖U‖ ≤ T) (ht : ε ≤ |R.scalar Tag.mark R.base U|),
        let y := Menu.fixed R Tag.mark hg.positive hε hT U hy ht
        Price.ColorRead V.h X.o (y.vector j i 0 (a+n+ℓ-i)) →
        ∃ z : Menu.Column X₀ y V.h hw.le (scale X.F ℓ).val m j i 0 (a+n+ℓ-i) C cost,
          Price.Exact sp X₀ y V.h hw.le z (bits ρ) ∧ Price.Lifted sp X₀ y V.h hw.le z) →
    Spatial.Observed X₀ Z R Tag.mark (bits ρ) Y hw hθ hg.positive hε hT l₀ b₀ g j₀ i₀ n
      C₀ D₀ cost₀ K hi →
    ExactBlock t J Z hw hθ R Tag.mark (bits ρ) Y hg.positive hε hT l₀ b₀ g j i n
      C D cost K hi := by
  intro X₀ V R Z hmenu h
  obtain ⟨Θ,inst,S,hη,hm,hr,hb₀,ho,hk₀,hrot,U,hz,ha,hst,hy,ht,_⟩ := h
  have ht' : S.weights.Realizes K S.mark S.r := by rw [hm,hr]; exact hk₀
  have hclr : 1 < S.clearance := by rw [hb₀]; exact hb
  have hcolor := Price.branch_color sp e V t (J.ends.trans t.book_ends) hd hg hs hk hl hB
    htest a₀ hη hm ho hz hst ht' hK hclr hε hT hy ht (Nat.sub_pos_of_lt hdepth).ne' j i
  obtain ⟨z,hex,hlift⟩ := hmenu (U R.base) hy ht hcolor
  have h₀ : S.op.base = X.F.slice X.o θ.width := by rw [ho]; rfl
  have hp := Bare.Rooted.prepared X₀ z g w hD hw hz hη h₀ (Meet.Terminal.rule hi 0)
  have hc := Bare.Rooted.priced X₀ z g w hD hw hz hη h₀ (Meet.Terminal.rule hi 0)
  refine ⟨Θ,inst,S,hη,hm,hr,hb₀,ho,hk₀,hrot,U,hz,ha,hst,hy,ht,z,hex,hlift,hp,hc,?_⟩
  intro x h₀ hx v hv
  exact template_trial t J he hw hθ z g hc h₀ hx hv

end Bare.Rooted.Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
