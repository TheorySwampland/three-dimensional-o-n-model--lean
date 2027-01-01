module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Blocks
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Ready

/-! Require spatial symmetry of the Fourier column itself at each admissible
level. Realizing the finite channel alone does not determine that column. -/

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

namespace Bare.Rooted.Stable.Spatial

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

variable (Z₀ : A → Mass X₀.F u)

def Calibrated (R : Replacement X₀.F u Δ σ) (mark : Fin 2 → A → ℝ)
    (ρ : Group3 →* Equiv.Perm A) (tr : Report.Trial (R.scalar mark R.base) c)
    (hw : η.val < θ.val) (hθ : θ.val ≤ 1/10) (hσ : 0 < σ)
    (hc : e < c) (hT : 0 < T) (t b₀ C₀ : ℝ)
    (g : Cluster.Scheme X₀.F u r H δ m a) (j i n : ℕ) (C D price : ℝ) : Prop :=
  ∀ (K : Reference.Channel (width m) A) (hi : Meet.Mixing.Interior K),
    Expansion K mark Δ C₀ t → Letter.Packet.Field.Symmetry.Compatible ρ K →
    ∃ (Θ : Type) (_ : Fintype Θ) (S : Step X₀.F u Δ σ m A Θ),
      S.η = θ ∧ S.mark = mark ∧ S.r = t ∧ S.clearance = b₀ ∧
      S.op = R ∧ S.weights.Realizes K mark t ∧
      Calibration.Symmetry.Spatial.Rotates ρ S.weights ∧
      (Interval.Estimate c e
        (fun y => R.scalar mark R.base (S.action (Orbit.project ρ) R.base (tr.line y))) →
        ∃ U, S.Branch (Orbit.project ρ) tr.base U ∧
          Calibration.Stationary.Attracts S (Orbit.project ρ) tr.base U ∧
          Calibration.Stationary.Stable S (Orbit.project ρ) tr.base Z₀ U ∧
          Matched X₀ R mark hw hθ hσ (sub_pos.mpr hc) hT g j i n C D price
            (Meet.Terminal.rule hi 0) U)

theorem blocks (hβ : X₀.F.period = width β) (hd : (M:ℝ)+4 < d)
    (sp : Flow.Spectrum Q Δ) (hg : Supply.Gap σ Q Δ d) (k : ℕ)
    (hw : η.val < θ.val) (hθ : θ.val ≤ 1/10)
    (hs : Δ+4*σ < 3/2) (hl : Placement.loss X₀.F θ.val ≤ σ)
    (b : Euclidean.Range u r H δ) (mark : Fin 2 → A → ℝ)
    (ρ : Group3 →* Equiv.Perm A) (hm : Calibration.Symmetry.Spatial.Plain ρ mark)
    (he : 0 < e) (hc : e < c)
    (ht : 0 ≤ t) (htu : t < u) (hb : u ≤ b₀) (hC₀ : 0 < C₀) :
    let R := (X₀.atWidth θ hθ).replacement hg sp k
    R.scalar mark R.base Z₀ = c → ∀ tr : Report.Trial (R.scalar mark R.base) c,
      ∃ (T : ℝ) (hT : 1 ≤ T), ∃ j i, ∃ C ≥ (1:ℝ), ∃ f : ℕ → ℝ, ∀ᶠ a in atTop,
      ∃ w : Lag.Collar X₀.F u r (r*δ/10) a, ∃ P D, ∀ᶠ n in atTop,
        let m := level X₀ β (a+n)
        ∃ g : Cluster.Scheme X₀.F u r H δ m a,
          Euclidean.BlockDepth X₀ w M m n C P D ∧
          Acceleration.rate (B^(a+n)) D d ∈ Set.Ioo (0:ℝ) (((width m:ℝ)^(M+1))⁻¹) ∧
          i < a+n+ℓ ∧ r/(width m:ℝ) * B^(a+n+ℓ-i) = (scale X₀.F i).val ∧
          Calibrated X₀ Z₀ R mark ρ tr hw hθ hg.positive hc (one_pos.trans_le hT)
            t b₀ C₀ g j i n C D (f (a+n)) := by
  intro R hZ₀ tr
  have hu := lt_of_le_of_lt ht htu
  obtain ⟨T,hT,hb₀⟩ := Calibration.Symmetry.Spatial.stable_ready R θ mark ρ hm tr he hc
    (Orbit.project_norm (F := X₀.F) (u := u) ρ) X₀.h.fit.one hu X₀.h.upper ht htu hb hC₀
    sp.positive.le hg.positive hs hl Z₀ hZ₀
  have hT₀ := one_pos.trans_le hT
  obtain ⟨j,i,C,hC,f,hf⟩ := Euclidean.blocks X₀ hβ hd sp hg k hw.le hθ b mark
    (sub_pos.mpr hc) hT₀
  refine ⟨T,hT,j,i,C,hC,f,?_⟩
  filter_upwards [hf] with a ha
  obtain ⟨w,P,D,hn⟩ := ha
  refine ⟨w,P,D,?_⟩
  obtain ⟨h₁,h₂⟩ := levels X₀ hβ a
  filter_upwards [hn,h₁.eventually hb₀,h₂] with n hn hk hp
  obtain ⟨g,hdepth,hrate,hi,heq,hz⟩ := hn
  refine ⟨g,hdepth,hrate,hi,heq,?_⟩
  intro K hK hE hcomp
  obtain ⟨Θ,inst,S,hη,hmark,hr,hclear,hop,hreal,hrot,hest⟩ := hk hp K hK hE hcomp
  refine ⟨Θ,inst,S,hη,hmark,hr,hclear,hop,hreal,hrot,fun htest => ?_⟩
  obtain ⟨U,hU,hy,hv,hat,hst⟩ := hest htest
  exact ⟨U,hU,hat,hst,matched X₀ R mark hw hθ hg.positive (sub_pos.mpr hc) hT₀
    g w hdepth j i (f (a+n)) hz rfl hU hη hop hy hv (Meet.Terminal.rule hK 0)⟩

end Bare.Rooted.Stable.Spatial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
