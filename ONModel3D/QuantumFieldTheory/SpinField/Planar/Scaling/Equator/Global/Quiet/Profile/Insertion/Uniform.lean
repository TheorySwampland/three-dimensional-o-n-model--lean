module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Trajectory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform contact coefficient on an entire visit. The scalar
was chosen before the exponential rate. At each inner radius one
can therefore take a rate small enough to avoid any loss in its price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open Critical Filter NonGaussian Real Set Stress.Fixed Stress.Fixed.Construction.Mesh
open Selection.Observation.Estimate
open Discrete (Raw vector signal signal_nonneg)
open Discrete.Change.Coarse (trajectory)
open Selection.Speed (spacing)
open Primitive (Control Family)
open Peak.Curvature (scale)
open Peak.Wall (Table Template)

variable {F : Frame} {U : Raw} {u B M H K : ℝ} {g : Control}

private theorem cheap (g : Control) (hu : 0 < u) : ∃ r ∈ Ioc 0 g.c, u^(-r) ≤ exp 1 := by
  let D := |log u|+1
  have hd : 0 < D := by unfold D; positivity
  let r := min g.c D⁻¹
  have hr : 0 < r := lt_min g.rate (inv_pos.mpr hd)
  have h₁ : r*D ≤ 1 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le).trans_eq
    (inv_mul_cancel₀ hd.ne')
  refine ⟨r,⟨hr,min_le_left ..⟩,?_⟩
  rw [rpow_def_of_pos hu,exp_le_exp]
  unfold D at h₁
  linarith only [h₁,hr,mul_le_mul_of_nonneg_left (neg_le_abs (log u)) hr.le]

def total (g : Control) (B K : ℝ) := 64^3*B + 64^4*g.cost*K*exp 1

theorem Located.entries (h : Located F.ν U F.t u B) (hν : IsFreeBoundaryState betaChi F.ν)
    (hV : F.V = vector (spacing F.t) U) {a : ℝ → ℝ}
    (hp : ∀ r ∈ Ioc 0 g.c, Primitive F.ν F.V (exp F.t) M g.c g.cost r (a r) F.A)
    (ha : ∀ r ∈ Ioc 0 g.c, a r ∈ Icc 0 K)
    (hw : u/64 ∈ Icc (exp (-(g.c*M))) (exp (g.c*M))) :
    Entries (exp F.t) u (total g B K) (Count.corrected (spacing F.t) U F.A) := by
  obtain ⟨r,hr,he⟩ := cheap g h.radius.1
  obtain ⟨h₁,h₂⟩ := ha r hr
  have h₃ := h.prepare hν hV (hp r hr) g.cost_pos.le h₁ ⟨hr.1.le,g.rate_le hr⟩ hw
  have h₄ := F.corrected_entries h₃ h.price h.scalar h.support
  refine ⟨h₄.scalar,h₄.support,fun i j => (h₄.price i j).trans (add_le_add le_rfl ?_)⟩
  have := g.cost_pos
  have hu := h.radius.1
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by positivity)) he
    (rpow_nonneg hu.le _) (mul_nonneg (by positivity) (h₁.trans h₂))

variable {ν : Grid.Law} {k : ℕ} {D α κ A ξ t₀ β T : ℝ}
    {Y : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)} {Z : ℝ → ℝ → ℝ → Observable}

def frame (ν : Grid.Law) (U : ℝ → Raw) (Z : ℝ → ℝ → ℝ → Observable) (L R t ρ : ℝ) : Frame :=
  ⟨ν,t,ρ,Z L R t,vector (spacing t) (U t)⟩

theorem uniform_flux (E : Count.Estimate ν)
    (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ)) (hp : Parameters α κ) (hA : 0 ≤ A)
    {W : Template (signal (trajectory ν k hk D α κ A))}
    (h : Table (trajectory ν k hk D α κ A) W α κ ξ t₀ K)
    (hw : Discrete.Common.TensorWindow (trajectory ν k hk D α κ A) ξ) (hβ : β+β < ξ)
    (hf : Family g ν Y O (fun t => vector (spacing t) (trajectory ν k hk D α κ A t))
      (signal (trajectory ν k hk D α κ A)) t₀ β T Z) :
    let V := trajectory ν k hk D α κ A
    ∃ C > (0:ℝ), ∀ᶠ t : ℝ in atTop, ∀ L R, T ≤ L → (∀ x ∈ Icc L R, Y x ∈ O) →
      g.span/g.c ≤ t-L → g.span/g.c ≤ R-t →
      ∀ u ∈ Ioc (0:ℝ) 1, exp (-(g.c * scale β L R t)) ≤ u/64 → ∀ ρ,
        let F := frame ν V Z L R t ρ
        Count.Local ν E.α (4096*Count.inner (exp t) u) (F.flux u) C := by
  intro V
  obtain ⟨B,hB,hb⟩ := located hν hk hp hA h.power h.unit h.room hw
  obtain ⟨H,hH,he⟩ := edge
  have hK : 0 ≤ K := (signal_nonneg V t₀).trans (h.cap _ le_rfl)
  have := E.positive
  have := Count.volumeCost_pos
  have := g.cost_pos
  refine ⟨9*(E.B*(Count.volumeCost*(H*33)*total g B (K+2))),by unfold total; positivity,?_⟩
  filter_upwards [hb,eventually_ge_atTop (1:ℝ)] with t hm ht L R hL ho hl hr u hu hsmall ρ F
  have h₀ := (div_pos g.span_pos g.rate).le
  have hm₀ : 0 ≤ scale β L R t := le_min (rpow_nonneg (zero_le_one.trans ht) _)
    (le_min (h₀.trans hl) (h₀.trans hr))
  have hm₁ : g.c * scale β L R t ≤ t^ξ :=
    (mul_le_of_le_one_left hm₀ (g.rate_le ⟨g.rate,le_rfl⟩)).trans
      ((min_le_left ..).trans (rpow_le_rpow_of_exponent_le ht hβ.le))
  have hx := hm u hu ((exp_le_exp.mpr (neg_le_neg hm₁)).trans hsmall)
  let a := fun r => Peak.amplitude (signal V) t₀ β r L R t
  have ha (r : ℝ) (hr' : r ∈ Ioc 0 g.c) : a r ∈ Icc 0 (K+2) := by
    have hs (s : ℝ) (_ : t₀ ≤ s) := signal_nonneg V s
    refine ⟨Peak.amplitude_nonneg hr'.1.le hs h.cap ..,?_⟩
    unfold a Peak.amplitude Peak.sigma
    linarith only [Selection.Speed.exponential_le hr'.1.le hs h.cap t,
      Selection.Speed.error_le_one (zero_le_one.trans ht) β,
      Peak.boundary_le_one hr'.1.le (sub_nonneg.mp (h₀.trans hl)) (sub_nonneg.mp (h₀.trans hr))]
  have hu' : u/64 ≤ exp (g.c * scale β L R t) :=
    (show u/64 ≤ 1 by linarith only [hu.2]).trans (one_le_exp (mul_nonneg g.rate.le hm₀))
  have hE := Located.entries (F := F) hx hν rfl (hf.primitive L R hL ho t hl hr) ha ⟨hsmall,hu'⟩
  exact F.flux_bound E he hH hu.1 hx.room hx.trace rfl hE

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end
