module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Ready.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Total

/-! Reserve any prescribed positive fraction of the fast rate for
the one-site term. This choice can be made before the branch, since
the decay constant does not depend on the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Ready

open Finset Filter Network Network.Flow
open Slot (Mass)
open Network.Eliminate (low)
open Letter.Period.Magnetic
open Report (Step colors vacuum)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration (level)
open Acceleration.Menu (level_limit)
open Carrier.Spin (Central)
open Meet.Terminal (rule)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] {F : Frame κ} {η : Wide}
    {u t d Δ p σ J C G α τ γ ε H r : ℝ} {m M : ℕ}
    {b : Physical.Block F m u t} {h : Slot.Room F u η γ} {o : F.Tables}
    {U : A → Mass F u} {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}

def Solution.relax (y : Solution b h o U hc J C) (hC : C ≤ G) :
    Solution b h o U hc J G where
  edit := y.edit
  fee := y.fee
  output := y.output
  zero := y.zero
  bound p V z hz he := (y.bound p V z hz he).trans (mul_le_mul_of_nonneg_right hC hz)
  exact := y.exact

theorem rate (h : Δ+(M:ℝ) < d) (hτ : 0 < τ) (G : ℝ) :
    ∀ᶠ B : ℝ in atTop, G * B^(Δ-d) ≤ τ * (B^M)⁻¹ := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr h)).const_mul G
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually_le_const hτ] with B hB he
  rw [show -(d-(Δ+(M:ℝ))) = Δ-d+(M:ℝ) by ring,
    Real.rpow_add hB,Real.rpow_natCast,← mul_assoc] at he
  rwa [← div_eq_mul_inv,le_div_iff₀ (pow_pos hB _)]

open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Initial.Orbit (project)

variable [Nonempty A] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} [FiniteDimensional ℝ (low Q Δ p)]
    (X : High.Supply κ Q Δ p d u η) {β : ℕ}

local notation "E" => Mass X.F u
local notation "Λ" => (A × Tag.Bits)

set_option maxHeartbeats 1100000 in
theorem branch (hβ : X.F.period = width β)
    (sp : Spectrum Q Δ) (g : High.Supply.Gap σ Q Δ d) (k : ℕ)
    (hd : (M:ℝ)+4 < d) (hs : Δ+4*σ < 3/2) (hη : Placement.loss X.F η.val ≤ σ)
    (hr : 0 ≤ r) (hrt : r < t) (ht : t < u) (hC : 0 < C)
    (ρ : Group3 →* Equiv.Perm A) (hε : 0 < ε) (hH : 0 < H) (hτ : 0 < τ) :
    let R := X.replacement g sp k
    ∀ᶠ N : ℕ in atTop,
      let m := level X β N
      ∀ (K : Reference.Channel (width m) Λ) (hc : Meet.Mixing.Interior K),
        Expansion K Tag.mark Δ C r → Central m (Local.border m t) (rule hc) ∧
        ∃ b : Physical.Block X.F m u t,
        ∀ (Θ : Type) (_ : Fintype Θ) (S : Step X.F u Δ σ m Λ Θ),
          S.op = R → S.η = η → ∀ Y U, S.Branch (project (bits ρ)) Y U →
          ‖U R.base‖ ≤ H → ε ≤ |R.scalar Tag.mark R.base (U R.base)| →
          ∃ J ≥ (1:ℝ), ∀ᶠ x in 𝓝 X.base,
            ∀ t₀ : High.Interpret.Stamp X.h X.m.a X.o x, X.Observed g k x t₀ →
            Nonempty (Solution b X.h (X.F.put X.o η.width x) (U x) hc J
              (τ * ((width m:ℝ)^M)⁻¹)) := by
  intro R
  obtain ⟨G,hG⟩ := calibration X hβ sp g k (by linarith only [hd,Nat.cast_nonneg (α := ℝ) M])
    hs hη hr hrt ht hC (Tag.mark : Fin 2 → Λ → ℝ) hε hH
  have he := rate (M := M) (Δ := Δ) (d := d)
    (by linarith only [hs,g.positive,hd]) hτ G
  filter_upwards [hG,(level_limit X hβ).eventually he] with N hN hrate
  intro m K hc hex
  obtain ⟨hh,b,hb⟩ := hN K hc hex
  refine ⟨hh,b,fun Θ _ S hop hη' Y U hU hu ha => ?_⟩
  obtain ⟨J,hJ,h⟩ := hb (U R.base) hu ha
  have hx : S.op.base = X.base := by rw [hop]; rfl
  have ht₀ := Stationary.total hU
  rw [hx,hη'] at ht₀
  have hf := hU.1.continuousAt
  rw [hx] at hf
  refine ⟨J,hJ,?_⟩
  filter_upwards [ht₀,(tendsto_id.prodMk_nhds hf.tendsto).eventually h]
    with x h₀ h₁ t₀ hobs
  have hp : Mark.Orbit.project (colors Tag.mark (U x)) = colors Tag.mark (U x) := by
    rw [← Initial.Orbit.colors_project ρ,h₀.2]
  obtain ⟨y⟩ := h₁ h₀.1 hp t₀ hobs
  exact ⟨y.relax hrate⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Ready
end
