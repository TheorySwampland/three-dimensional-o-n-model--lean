module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Entry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Project
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For one public design the reading of the root by separated outer spins
converges along every realization of a law. The value depends on the law,
the design, the physical size of the net and the outer points, and not on
the realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress (position)
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Fixed.Construction.Posterior (Controlled)
open Stress.Shear.Net.Law
open Stress.Shear.Net.Law.Limit (Key Data color spin tests vector project Joint measurable_root)
open Equator.Rigid.Special.Report.Mesh (cellTests cellTests_eq)
open scoped Topology

/-- Sequences with common approximate values have a common limit. -/
theorem common_limit {ι : Type*} (X : ι → ℕ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ V : ℝ, ∀ i, ∀ᶠ j in atTop, |X i j - V| ≤ ε) :
    ∃ V : ℝ, ∀ i, Tendsto (X i) atTop (𝓝 V) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0,fun i => (hι.false i).elim⟩
  have hc : CauchySeq (X i₀) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨V,hV⟩ := h (ε/3) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hV i₀)
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq]
    have := abs_sub_le (X i₀ n) V (X i₀ N)
    have h₂ := hN N le_rfl
    rw [abs_sub_comm] at h₂
    linarith [hN n hn]
  obtain ⟨V,hV⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨V,fun i => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨U,hU⟩ := h (ε/3) (by positivity)
  have hd : |V - U| ≤ ε/3 := le_of_tendsto (hV.sub_const U).abs (hU i₀)
  filter_upwards [hU i] with j hj
  rw [Real.dist_eq]
  have := abs_sub_le (X i j) U V
  rw [abs_sub_comm] at hd
  linarith

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ)
    {M : ℝ} (t : Spacing) (ω : Grid.Net.Public H)
variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C ρ : ℝ} {n : ℕ}

/-- A realization with a net of exact physical size. -/
structure NetRow (S : LatticeFamily) (Q : FieldLaw 2) (y : Config 2 n) (t : Spacing)
    extends Row S Q y where
  ℓ : ℕ → ℝ
  exact : ∀ᶠ j in atTop, (a j).val * ℓ j = t.val

theorem entry_first {b : Length.Band} {z : Spacing} {B : ℝ} {L : ℕ} (hB : 0 ≤ B)
    (l : Fin n → Fin 2) (w : Fin n → Site)
    (h : ∀ X : SpinConfiguration 2 → ℝ, Continuous X → DependsOn X (box L : Set Site) →
      |entry b z X l w| ≤ B^n * ∫ σ, |Contact.project b (box L) X σ| ∂(XY.freeState b).toMeasure)
    {X Y : SpinConfiguration 2 → ℝ} (hX : Continuous X) (hY : Continuous Y)
    (hXd : DependsOn X (box L : Set Site)) (hYd : DependsOn Y (box L : Set Site)) :
    |entry b z X l w - entry b z Y l w| ≤
      B^n * ∫ σ, |X σ - Y σ| ∂(XY.freeState b).toMeasure := by
  have hs : entry b z X l w - entry b z Y l w = entry b z (X - Y) l w := by
    have h₁ := entry_smul b z (-1) Y l w
    have h₂ := entry_add b z (W := fun σ => -1 * Y σ) hX (continuous_const.mul hY) l w
    rw [h₁] at h₂
    rw [show (X - Y) = fun σ => X σ + -1 * Y σ by funext σ; simp only [Pi.sub_apply]; ring,h₂]
    ring
  rw [hs]
  refine (h _ (hX.sub hY) fun σ τ he => ?_).trans
    (mul_le_mul_of_nonneg_left (project_first b (box L) (hX.sub hY)) (pow_nonneg hB n))
  rw [Pi.sub_apply,Pi.sub_apply,hXd he,hYd he]

theorem root_value (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hk : 4 ≤ (k:ℝ)) (hM : 1 ≤ M) (v : Weight (Grid.Net.Index k M))
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hsize : 204 * t.val * M ≤ ρ) (Q : FieldLaw 2)
    (l : Fin n → Fin 2) {y : Config 2 n} (hy : Apart (2*ρ) y) :
    ∃ V : ℝ, ∀ r : NetRow S Q y t, Tendsto (fun j => entry (r.b j) (r.z j)
      (Response.Root.root (XY.freeState (r.b j)) M v
        (Grid.Net.table W (XY.freeState (r.b j)) H k (r.ℓ j) M ω)) l (r.w j)) atTop (𝓝 V) := by
  have hk₁ : 1 ≤ (k:ℝ) := by linarith
  have ht : 0 < t.val := t.property
  obtain ⟨B,hB,hent⟩ := entry_bound hg hη hc hC hρ hρ'
  let F := tests W H k hk₁ M 3 t ω blank (unitMass Q t.val) 0
  have hF (i) (x : Point 2) (hx : x ∈ tsupport ⇑(F i)) : ‖x‖ ≤ ρ := by
    refine (tests_support W H k hk₁ t ω hM _ i x hx).trans ?_
    have : 0 ≤ t.val * M := by positivity
    linarith
  have hyi : Function.Injective y := fun i j hij => by
    by_contra hne
    have := hy.2 i j hne
    rw [hij,sub_self,norm_zero] at this
    linarith
  have hFc (i) : HasCompactSupport ⇑(F i) :=
    (isCompact_closedBall (0 : Point 2) ρ).of_isClosed_subset
    (isClosed_tsupport _) fun x hx => by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hF i x hx
  let T₀ := Grid.Net.table W (XY.freeState NonGaussian.betaChi) H k 1 M ω
  refine common_limit _ fun ε hε => ?_
  let A := B^n + 1
  have hA : 0 < A := by have := pow_nonneg hB n; unfold A; linarith
  obtain ⟨p,hp⟩ := root_polynomial (project Q color F) T₀ M v (ε := ε/(3*A)) (by positivity)
  obtain ⟨V,hV⟩ := polynomial_limit (S := S) (Q := Q) hS hg hη hc hC color hFc l hyi hρ
    (fun i j x hx => by
      have h₁ := hy.1 j
      have h₂ := norm_sub_norm_le (y j) x
      rw [norm_sub_rev] at h₂
      linarith [hF i x hx]) (fun i j hij => by linarith [hy.2 i j hij]) p
  refine ⟨V,fun r => ?_⟩
  have hreg (j : ℕ) := Length.Newton.Reconstruction.law_regular (S := S)
    (Length.Return.Active.band (r.b j)) hS (fun _ => r.z j) (r.a j)
  have hjoint := recording W H k hk₁ (M := M) t ω blank r.real hS hg hη hc hC r.exact
  have hmove := polynomial_motion hreg r.real.field color
    (cell_motion W H k hk₁ (M := M) t ω blank r.real.fine r.exact
      (conversion_limit r.real hS hg hη hc hC t.property r.exact)) p
  have hd : Tendsto (fun j => (r.a j).val⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨r.real.fine,.of_forall fun j => (r.a j).property⟩)
  obtain ⟨c₀,B₀,hc₀,hB₀,_,hctl⟩ := hjoint.bounded
  have hnear : ∀ᶠ j in atTop, Apart ρ (position (r.a j) ∘ r.w j) := by
    filter_upwards [Metric.tendsto_nhds.mp r.near ρ hρ] with j hj
    have hh (i) : ‖(position (r.a j) ∘ r.w j) i - y i‖ ≤ ρ := by
      rw [← dist_eq_norm]
      exact (dist_le_pi_dist _ y i).trans hj.le
    constructor
    · intro i
      have h₁ := norm_sub_norm_le (y i) ((position (r.a j) ∘ r.w j) i)
      rw [norm_sub_rev] at h₁
      linarith [hy.1 i,hh i]
    · intro i i' hi
      have he : y i - y i' = ((position (r.a j) ∘ r.w j) i - (position (r.a j) ∘ r.w j) i') -
        ((position (r.a j) ∘ r.w j) i - y i) + ((position (r.a j) ∘ r.w j) i' - y i') := by abel
      have h₁ := (norm_add_le (((position (r.a j) ∘ r.w j) i - (position (r.a j) ∘ r.w j) i') -
        ((position (r.a j) ∘ r.w j) i - y i)) ((position (r.a j) ∘ r.w j) i' - y i')).trans
          (add_le_add (norm_sub_le _ _) le_rfl)
      rw [← he] at h₁
      linarith [hy.2 i i' hi,hh i,hh i']
  filter_upwards [hp _ hjoint,hmove.eventually_le_const (by positivity : 0 < ε/(3*A)),
    (Metric.tendsto_nhds.mp (hV r.toRow) (ε/3) (by positivity)),hent Q r.b r.a r.z r.real,hnear,
    r.exact,hctl,hd.eventually_ge_atTop (4/t.val + 2/ρ)] with j h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  let ν := XY.freeState (r.b j)
  let T := Grid.Net.table W ν H k (r.ℓ j) M ω
  let P := channelLaw W H k hk₁ (M := M) t ω blank S (r.b j) (r.a j) (r.z j) (r.ℓ j)
  let X (σ : SpinConfiguration 2) := spin T (fun _ => r.z j) (r.a j) blank 0 σ
  let Y (σ : SpinConfiguration 2) := vector color F ((r.z j).val • S (r.a j) σ)
  have ha : 0 < (r.a j).val := (r.a j).property
  have hℓ : r.ℓ j = t.val * (r.a j).val⁻¹ := by
    rw [← h₆]
    field_simp
  have hℓ₄ : 4 ≤ r.ℓ j := by
    have h₉ : 4/t.val ≤ (r.a j).val⁻¹ := le_trans (by linarith [show 0 < 2/ρ by positivity]) h₈
    rw [hℓ]
    rwa [div_le_iff₀ ht,mul_comm] at h₉
  let L := ⌊ρ * (r.a j).val⁻¹⌋₊
  have haL : (r.a j).val * L ≤ ρ := by
    refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) ha.le).trans_eq ?_
    rw [mul_left_comm,mul_inv_cancel₀ ha.ne',mul_one]
  have haL' : ρ < (r.a j).val * (L+1) := by
    have := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (ρ * (r.a j).val⁻¹)) ha
    rwa [mul_left_comm,mul_inv_cancel₀ ha.ne',mul_one] at this
  have hreach : Grid.Net.reach (r.ℓ j) M ≤ L := by
    refine Nat.le_floor ?_
    have h₉ : 2/ρ ≤ (r.a j).val⁻¹ := le_trans (by linarith [show 0 < 4/t.val by positivity]) h₈
    rw [div_le_iff₀ hρ,mul_comm] at h₉
    have h₁₀ := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 102 * r.ℓ j * M)).le
    have h₁₁ := mul_le_mul_of_nonneg_right hsize (inv_nonneg.mpr ha.le)
    refine h₁₀.trans ?_
    rw [hℓ]
    linarith
  have hpres := channel_preserving W H k hk₁ (M := M) t ω blank hS hk hM (r.b j) (r.a j) (r.z j)
    hℓ₄ h₆
  have hXL : DependsOn X (box L : Set Site) :=
    (spin_local (fun _ => Stress.Fixed.Construction.Signal.field_dependsOn _ _ _)
    (fun _ _ _ => Stress.Fixed.Construction.Signal.field_dependsOn _ _ _) _ _).mono
      (Finset.coe_subset.mpr (Critical.Cut.box_subset hreach))
  have hXv : X = fun σ => vector color (cellTests W H k hk₁ M t ω blank ν (fun _ => r.z j) (r.a j)
      (r.ℓ j) 0) ((r.z j).val • S (r.a j) σ) :=
    funext fun σ => (cellTests_eq W H k hk₁ t ω blank hS hk hM hℓ₄ h₆ 0 σ).symm
  have hXc : Continuous X := by
    rw [hXv]
    exact continuous_pi fun i => field_continuous hS _ _ _
  have hYc : Continuous Y := continuous_pi fun i => field_continuous hS _ _ _
  have hYL : DependsOn Y (box L : Set Site) := fun σ τ he =>
    funext fun i => field_local hS (r.a j) (r.z j) (hF i) haL' (color i) he
  have hroot : Response.Root.root ν M v T = fun σ => Limit.root P T M v (X σ) :=
    funext fun σ => (root_channel hpres hc₀ hB₀ h₇ M v σ).symm
  have hRc : Continuous fun x => Limit.root P T M v x := (root_regular hc₀ hB₀ h₇ T M v).1
  have hpc : Continuous fun x : Data (Grid.Net.Index k M) => MvPolynomial.eval x p :=
    MvPolynomial.continuous_eval p
  have hfirst (U U' : SpinConfiguration 2 → ℝ) (hU : Continuous U) (hU' : Continuous U')
      (hd : DependsOn U (box L : Set Site)) (hd' : DependsOn U' (box L : Set Site)) :=
    entry_first (z := r.z j) hB l (r.w j)
      (fun Z hZ hZd => h₄ n l (r.w j) h₅ L haL Z hZ hZd) hU hU' hd hd'
  have e₁ := hfirst (fun σ => Limit.root P T M v (X σ)) (fun σ => MvPolynomial.eval (X σ) p)
    (hRc.comp hXc) (hpc.comp hXc) (fun σ τ he => congrArg (fun x => Limit.root P T M v x) (hXL he))
    (fun σ τ he => congrArg (fun x => MvPolynomial.eval x p) (hXL he))
  have e₂ := hfirst (fun σ => MvPolynomial.eval (X σ) p) (fun σ => MvPolynomial.eval (Y σ) p)
    (hpc.comp hXc) (hpc.comp hYc) (fun σ τ he => congrArg (fun x => MvPolynomial.eval x p) (hXL he))
    (fun σ τ he => congrArg (fun x => MvPolynomial.eval x p) (hYL he))
  have i₁ : (∫ σ, |Limit.root P T M v (X σ) - MvPolynomial.eval (X σ) p| ∂ν.toMeasure) ≤
      ε/(3*A) := by
    refine le_of_eq_of_le ?_ h₁
    exact (Limit.integral_of_preserving hpres
      (F := fun x => |Limit.root P T M v x - MvPolynomial.eval x p|)
      ((hRc.sub hpc).abs.measurable)).symm
  have i₂ : (∫ σ, |MvPolynomial.eval (X σ) p - MvPolynomial.eval (Y σ) p| ∂ν.toMeasure) ≤
      ε/(3*A) := by
    refine le_of_eq_of_le ?_ h₂
    have hm := (lattice_scaled hS (fun _ => r.z j) (r.a j)).1
    refine Eq.trans ?_ (integral_map hm.aemeasurable (Continuous.aestronglyMeasurable
      (((hpc.comp (Limit.continuous_vector color _)).sub
        (hpc.comp (Limit.continuous_vector color F))).abs))).symm
    simp only [hXv]
    rfl
  have hBA : B^n * (ε/(3*A)) ≤ ε/3 := by
    have : B^n ≤ A := by unfold A; linarith
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq ?_
    field_simp
  rw [Real.dist_eq] at h₃
  change |entry (r.b j) (r.z j) (Response.Root.root ν M v T) l (r.w j) - V| ≤ ε
  rw [hroot]
  have f₁ := e₁.trans ((mul_le_mul_of_nonneg_left i₁ (pow_nonneg hB n)).trans hBA)
  have f₂ := e₂.trans ((mul_le_mul_of_nonneg_left i₂ (pow_nonneg hB n)).trans hBA)
  have g₁ := abs_sub_le (entry (r.b j) (r.z j) (fun σ => Limit.root P T M v (X σ)) l (r.w j))
    (entry (r.b j) (r.z j) (fun σ => MvPolynomial.eval (X σ) p) l (r.w j)) V
  have g₂ := abs_sub_le (entry (r.b j) (r.z j) (fun σ => MvPolynomial.eval (X σ) p) l (r.w j))
    (entry (r.b j) (r.z j) (fun σ => MvPolynomial.eval (Y σ) p) l (r.w j)) V
  linarith [h₃.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read
end
