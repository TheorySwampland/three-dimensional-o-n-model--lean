module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Priced

/-! Keep the original branch, exterior estimates and menu while
introducing the discounted row. The collar is the one supplied with
the observed block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic.Report (Step Replacement)
open Letter.Period.Magnetic.Initial
open scoped Classical Topology

namespace Bare.Rooted

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (X₀ : Supply κ Q Δ p d u η)
    {β M a n m j i ℓ : ℕ} {H δ C P D σ ε T : ℝ}

local notation "r" => Subtype.val (scale X₀.F ℓ)
local notation "B" => X₀.F.ratio.val

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Letter.Period.Magnetic
open Speed.Depth.Chain.Lookup.Symmetry

variable {c e t b₀ C₀ : ℝ}

open Critical
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (bits)
open Letter.Packet.Field.Radial (System)
open Reference (Reader)
open Gain.Ladder (tri width_tri)

variable {R : Replacement X₀.F u Δ σ} {mark : Fin 2 → A → ℝ}
    {ρ : Group3 →* Equiv.Perm A} {Y : A → Mass X₀.F u} {price : ℝ}
    {hw : η.val < θ.val} {hθ : θ.val ≤ 1/10} {hσ : 0 < σ} {hε : 0 < ε} {hT : 0 < T}
    {K : Reference.Channel (width m) A} {hi : Meet.Mixing.Interior K}

def JointTrial (R : Replacement X₀.F u Δ σ) (mark : Fin 2 → A → ℝ)
    (ρ : Group3 →* Equiv.Perm A) (Y : A → Mass X₀.F u)
    (hw : η.val < θ.val) (hθ : θ.val ≤ 1/10) (hσ : 0 < σ)
    (hε : 0 < ε) (hT : 0 < T) (t b₀ : ℝ)
    (g : Cluster.Scheme X₀.F u r H δ m a) (j i n : ℕ) (C D price : ℝ)
    (K : Reference.Channel (width m) A) (hi : Meet.Mixing.Interior K) : Prop :=
    ∃ (Θ : Type) (_ : Fintype Θ) (S : Step X₀.F u Δ σ m A Θ),
      S.η = θ ∧ S.mark = mark ∧ S.r = t ∧ S.clearance = b₀ ∧ S.op = R ∧
      S.weights.Realizes K mark t ∧
      ∃ U : Table.Map X₀.F.Tone → A → Mass X₀.F u, S.Branch (Orbit.project ρ) Y U ∧
        Calibration.Stationary.Attracts S (Orbit.project ρ) Y U ∧
        ∃ hy : ‖U R.base‖ ≤ T, ∃ ht : ε ≤ |R.scalar mark R.base (U R.base)|,
          ∃ z : Menu.Column X₀ (Menu.fixed R mark hσ hε hT (U R.base) hy ht)
            (X₀.atWidth θ hθ).h hw.le r m j i 0 (a+n+ℓ-i) C price,
          Prepared X₀ z g n D hw (Meet.Terminal.rule hi 0) U ∧
          Priced X₀ z g n D hw (Meet.Terminal.rule hi 0) U

theorem Observed.priced {g : Cluster.Scheme X₀.F u r H δ m a}
    (h : Observed X₀ R mark ρ Y hw hθ hσ hε hT t b₀ g j i n C D price K hi)
    (w : Lag.Collar X₀.F u r (r*δ/10) a) (hd : Euclidean.BlockDepth X₀ w M m n C P D)
    (hb : R.base = X₀.F.slice X₀.o θ.width) :
    JointTrial X₀ R mark ρ Y hw hθ hσ hε hT t b₀ g j i n C D price K hi := by
  obtain ⟨Θ,inst,S,hη,hm,hr,hb₀,ho,hk,U,hz,ha,hy,ht,z,hp⟩ := h
  refine ⟨Θ,inst,S,hη,hm,hr,hb₀,ho,hk,U,hz,ha,hy,ht,z,hp,?_⟩
  exact Bare.Rooted.priced X₀ z g w hd hw hz hη (by rw [ho,hb]) _

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
