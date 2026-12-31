module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Level

/-! The selected menu is evaluated on the same stationary branch as the
background. Its private rule is fixed in the conclusion. -/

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

def Matched (R : Replacement X₀.F u Δ σ) (mark : Fin 2 → A → ℝ)
    (hw : η.val < θ.val) (hθ : θ.val ≤ 1/10) (hσ : 0 < σ) (hε : 0 < ε) (hT : 0 < T)
    (g : Cluster.Scheme X₀.F u r H δ m a)
    (j i n : ℕ) (C D price : ℝ) (K : Word A m → Law A)
    (U : Table.Map X₀.F.Tone → A → Mass X₀.F u) : Prop :=
  ∃ hy : ‖U R.base‖ ≤ T, ∃ ht : ε ≤ |R.scalar mark R.base (U R.base)|,
    ∃ z : Menu.Column X₀ (Menu.fixed R mark hσ hε hT (U R.base) hy ht)
        (X₀.atWidth θ hθ).h hw.le r m j i 0 (a+n+ℓ-i) C price,
      Prepared X₀ z g n D hw K U

theorem matched (R : Replacement X₀.F u Δ σ) (mark : Fin 2 → A → ℝ)
    (hw : η.val < θ.val) (hθ : θ.val ≤ 1/10) (hσ : 0 < σ) (hε : 0 < ε) (hT : 0 < T)
    (g : Cluster.Scheme X₀.F u r H δ m a) (w : Lag.Collar X₀.F u r (r*δ/10) a)
    (hd : Euclidean.BlockDepth X₀ w M m n C P D) (j i : ℕ) (price : ℝ)
    (hm : ∀ (Y : A → Mass X₀.F u) (hy : ‖Y‖ ≤ T) (ht : ε ≤ |R.scalar mark R.base Y|),
      Nonempty (Menu.Column X₀ (Menu.fixed R mark hσ hε hT Y hy ht)
        (X₀.atWidth θ hθ).h hw.le r m j i 0 (a+n+ℓ-i) C price))
    {Θ : Type} [Fintype Θ] {Z : Step X₀.F u Δ σ m A Θ} {ρ : Group3 →* Equiv.Perm A}
    {Y : A → Mass X₀.F u} {U : Table.Map X₀.F.Tone → A → Mass X₀.F u}
    (hb : R.base = X₀.F.slice X₀.o θ.width) (hz : Z.Branch (Orbit.project ρ) Y U)
    (hη : Z.η = θ) (hop : Z.op = R) (hy : ‖U R.base‖ ≤ T)
    (ht : ε ≤ |R.scalar mark R.base (U R.base)|) (K : Word A m → Law A) :
    Matched X₀ R mark hw hθ hσ hε hT g j i n C D price K U := by
  obtain ⟨z⟩ := hm _ hy ht
  refine ⟨hy,ht,z,prepared X₀ z g w hd hw hz hη ?_ K⟩
  rw [hop,hb]

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
