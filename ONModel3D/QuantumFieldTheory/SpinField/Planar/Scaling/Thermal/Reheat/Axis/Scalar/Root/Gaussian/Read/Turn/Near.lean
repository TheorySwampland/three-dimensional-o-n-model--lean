module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Design
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Design
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Project
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Regular
import Mathlib.Tactic.Linarith

/-! A polynomial close to the limiting root reads the root on all
realizations. The factor depends only on the size and the number of the
outer points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress (position)
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Fixed.Construction.Posterior (Controlled)
open Stress.Shear.Net.Law
open Stress.Shear.Net.Law.Limit (Key Data color spin tests vector project Joint)
open Equator.Rigid.Special.Report.Mesh (cellTests cellTests_eq)
open scoped Topology

theorem root_transfer {I : Type} [Fintype I] {p : ℕ → ProbabilityMeasure (Data I)}
    {q : ProbabilityMeasure (Data I)} (h : Joint p q) (T : Grid.Table I) (M : ℝ) (w : Weight I)
    (P : MvPolynomial (Key I) ℝ) :
    Tendsto (fun j => ∫ x, |Limit.root (p j) T M w x - MvPolynomial.eval x P| ∂(p j).toMeasure)
      atTop (𝓝 (∫ x, |Limit.root q T M w x - MvPolynomial.eval x P| ∂q.toMeasure)) := by
  obtain ⟨F,c,B,hF,hq,hp⟩ := h.path
  have ht := hF.root_tame T M (w := fun _ => w) fun _ _ _ _ _ => continuous_const
  have hl := hF.tendsto_integral (ht.sub (polynomial_tame hF P)).abs
  rw [hq] at hl
  exact hl.congr' (hp.mono fun j he => by rw [he])

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ)
    {M : ℝ} (t : Spacing) (ω : Grid.Net.Public H)
variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C ρ : ℝ} {n : ℕ}

theorem root_near (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hk : 4 ≤ (k:ℝ)) (hk₁ : 1 ≤ (k:ℝ)) (hM : 1 ≤ M)
    (v : Weight (Grid.Net.Index k M)) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hsize : 204 * t.val * M ≤ ρ) (Q : FieldLaw 2) (l : Fin n → Fin 2) {y : Config 2 n}
    (hy : Apart (2*ρ) y) : ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε →
      ∀ p : MvPolynomial (Key (Grid.Net.Index k M)) ℝ,
      let F := tests W H k hk₁ M 3 t ω blank (unitMass Q t.val) 0
      let T₀ := Grid.Net.table W (XY.freeState NonGaussian.betaChi) H k 1 M ω
      (∫ x, |Limit.root (project Q color F) T₀ M v x - MvPolynomial.eval x p|
        ∂(project Q color F).toMeasure) < ε →
      ∀ V : ℝ, (∀ r : Row S Q y, Tendsto (fun j => entry (r.b j) (r.z j)
        (fun σ => MvPolynomial.eval (vector color F ((r.z j).val • S (r.a j) σ)) p) l (r.w j))
          atTop (𝓝 V)) →
      ∀ r : NetRow S Q y t, ∀ᶠ j in atTop, |entry (r.b j) (r.z j)
        (Response.Root.root (XY.freeState (r.b j)) M v
          (Grid.Net.table W (XY.freeState (r.b j)) H k (r.ℓ j) M ω)) l (r.w j) - V| ≤ A * ε := by
  have ht : 0 < t.val := t.property
  obtain ⟨B,hB,hent⟩ := entry_bound (S := S) hg hη hc hC hρ hρ'
  refine ⟨2*B^n+1,by positivity,fun ε hε p => ?_⟩
  intro F T₀ hp V hV r
  have hF (i) (x : Point 2) (hx : x ∈ tsupport ⇑(F i)) : ‖x‖ ≤ ρ := by
    refine (tests_support W H k hk₁ t ω hM _ i x hx).trans ?_
    have : 0 ≤ t.val * M := by positivity
    linarith
  have hreg (j : ℕ) := Length.Newton.Reconstruction.law_regular (S := S)
    (Length.Return.Active.band (r.b j)) hS (fun _ => r.z j) (r.a j)
  have hjoint := recording W H k hk₁ (M := M) t ω blank r.real hS hg hη hc hC r.exact
  have hjoint_near := (root_transfer hjoint T₀ M v p).eventually_le_const hp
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
  filter_upwards [hjoint_near,hmove.eventually_le_const hε,
    (Metric.tendsto_nhds.mp (hV r.toRow) ε hε),hent Q r.b r.a r.z r.real,hnear,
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
      ε := by
    refine le_of_eq_of_le ?_ h₁
    exact (Limit.integral_of_preserving hpres
      (F := fun x => |Limit.root P T M v x - MvPolynomial.eval x p|)
      ((hRc.sub hpc).abs.measurable)).symm
  have i₂ : (∫ σ, |MvPolynomial.eval (X σ) p - MvPolynomial.eval (Y σ) p| ∂ν.toMeasure) ≤
      ε := by
    refine le_of_eq_of_le ?_ h₂
    have hm := (lattice_scaled hS (fun _ => r.z j) (r.a j)).1
    refine Eq.trans ?_ (integral_map hm.aemeasurable (Continuous.aestronglyMeasurable
      (((hpc.comp (Limit.continuous_vector color _)).sub
        (hpc.comp (Limit.continuous_vector color F))).abs))).symm
    simp only [hXv]
    rfl
  rw [Real.dist_eq] at h₃
  change |entry (r.b j) (r.z j) (Response.Root.root ν M v T) l (r.w j) - V| ≤ (2*B^n+1)*ε
  rw [hroot]
  have f₁ := e₁.trans (mul_le_mul_of_nonneg_left i₁ (pow_nonneg hB n))
  have f₂ := e₂.trans (mul_le_mul_of_nonneg_left i₂ (pow_nonneg hB n))
  have g₁ := abs_sub_le (entry (r.b j) (r.z j) (fun σ => Limit.root P T M v (X σ)) l (r.w j))
    (entry (r.b j) (r.z j) (fun σ => MvPolynomial.eval (X σ) p) l (r.w j)) V
  have g₂ := abs_sub_le (entry (r.b j) (r.z j) (fun σ => MvPolynomial.eval (X σ) p) l (r.w j))
    (entry (r.b j) (r.z j) (fun σ => MvPolynomial.eval (Y σ) p) l (r.w j)) V
  linarith [h₃.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn
end
