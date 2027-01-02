module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width.Simultaneous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Output

/-! Reserve the singleton contraction before choosing the block. The private
trial and the physical activity then read one stationary branch through the same probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width

open Finset Filter Network Network.Flow
open Network.Eliminate (low Label)
open High.Interpret (Stamp)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (X : High.Supply κ Q Δ p d u η)
    (hw : η.val ≤ θ.val) (hθ : θ.val ≤ 1/10)

local notation "Y" => X.atWidth θ hθ
local notation "w" => X.F.widen η.val θ.val

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Spectrum Q Δ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {n₀ β₀ ℓ : ℕ} {r₀ r₁ L price : ℝ}
    {y : OrthonormalBasis (Fin n₀) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {c₀ : κ → Label r₀ r₁ →₀ ℝ} {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (book : Grade.Template sp e q y r₀ r₁ L β₀ ℓ c₀ d₀ price)
    (hbook : X.F.ends = book.book.ends)

set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1500000

open Slot (Mass)
open Recovery.Letter
open Restart.Symmetry (Group3 bits)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery (reprice)
open Report (Step colors vacuum)
open Symmetry.Spatial (Strong Rotates)
open Initial.Orbit (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration (level)
open Meet.Terminal (rule)
open Gap.Broad (Buffer Solution)
open Gap.Broad.Exchange (Selected)

variable {A : Type} [Fintype A] [Nonempty A] {β M : ℕ}
    {r δ σ t c C ε H : ℝ} (l : Length X.F u r δ)

local notation "Λ" => (A × Tag.Bits)
local notation "R" => reprice (F := X.F) (le_refl u) hw

include book hbook in
theorem physical (hβ : X.F.period = width β)
    (g : High.Supply.Gap σ Q Δ d) (k : ℕ)
    (hd : (M:ℝ)+4 < d) (hs : Δ+4*σ < 3/2) (hη : Placement.loss X.F η.val ≤ σ)
    (hr : 0 ≤ c) (hrt : c < t) (ht : t < u) (hC : 0 < C)
    (ρ : Group3 →* Equiv.Perm A) (hε : 0 < ε) (hH : 0 < H) :
    let op := (Y).replacement g sp k
    ∀ᶠ N : ℕ in atTop,
      let m := level X β N
      ∀ (K : Reference.Channel (width m) Λ) (hc : Meet.Mixing.Interior K),
        Expansion K Tag.mark Δ C c → Carrier.Tier.Respects (bits ρ) K →
        Carrier.Spin.Central m (Gap.Local.border m t) (rule hc) ∧
        ∃ b : Buffer X.F m u (Length.width X.F δ) t,
        ∀ (Θ : Type) (_ : Fintype Θ) (S : Step X.F u Δ σ m Λ Θ),
          S.op = op → S.η = θ → S.mark = Tag.mark → Rotates (bits ρ) S.weights →
          ∀ Z U a, S.Branch (project (bits ρ)) Z U →
          Stationary.Stable S (project (bits ρ)) Z
            (Letter.Period.Magnetic.Recovery.Local.Start.initial (Y).h X.c a Δ) U →
          ‖U op.base‖ ≤ H → ε ≤ |op.scalar Tag.mark op.base (U op.base)| →
          Strong (bits ρ) θ (U op.base) ∧
          ∃ J ≥ (1:ℝ), ∀ᶠ x in 𝓝 X.base,
            ∀ T : Stamp X.h X.m.a X.o x, X.Observed g k x T → Preserved X x →
            (∀ n v, Turn.Fixed η v → Turn.Fixed η (X.arc n x v)) ∧
            Strong (bits ρ) θ (U (w x)) ∧ Strong (bits ρ) η (R ∘ U (w x)) ∧
            (∑ a, R (U (w x) a) = vacuum X.F u η) ∧
            Precision.Activity.size (R ∘ U (w x)) ≤ (Fintype.card Λ:ℝ) * (H+1) ∧
            ∃ z : Solution b X.h (X.F.put X.o η.width x) (R ∘ U (w x)) hc J
              (fraction l η * ((width m:ℝ)^M)⁻¹), Selected (bits ρ) z ∧ Continuous z.output := by
  intro op
  filter_upwards [correction X hw hθ l.broad hβ sp g k hd hs hη hr hrt ht hC ρ hε hH
    (fraction_pos l η)] with N hN m K hc hex hK
  obtain ⟨hh,b,hb⟩ := hN K hc hex hK
  refine ⟨hh,b,fun Θ _ S ho he hm hrot Z U a hU hZ hu ha => ?_⟩
  obtain ⟨J,hJ,h⟩ := hb Θ _ S ho he hm hrot Z U a hU hZ hu ha
  have hb₀ : w X.base = op.base := X.F.slice_widen X.stable η θ hw
  have hbase := (covariance X hw hθ sp g k ho he hm hrot a hU hZ).self_of_nhds
  rw [hb₀] at hbase
  refine ⟨(hbase ((Turn.at_base sp e (Y) book hbook).compress g k)).1,J,hJ,?_⟩
  have hc₀ := hU.1.continuousAt
  rw [ho] at hc₀
  have ht₀ : Tendsto w (𝓝 X.base) (𝓝 op.base) := by
    rw [← hb₀]
    exact (w).continuous.tendsto _
  have hh₀ : ‖U op.base‖ < H + 1 := hu.trans_lt (lt_add_one _)
  filter_upwards [h,simultaneous X hw hθ book hbook,
    (hc₀.tendsto.comp ht₀).norm.eventually_le_const hh₀] with x hx hx' hsize T hobs hT
  obtain ⟨hw₀,hw₁⟩ := hx' T hobs.magnetic.similar hT
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hx T hobs hT (hw₁.compress g k)
  refine ⟨fun n v hv f => hw₀.arc n f _ _ (hv f),h₁,h₂,h₃,?_,h₄⟩
  refine le_trans (sum_le_sum (s := univ) (g := fun _ => H+1) fun a _ =>
    (norm_le_pi_norm (R ∘ U (w x)) a).trans ((bound hw).trans hsize)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width
end
