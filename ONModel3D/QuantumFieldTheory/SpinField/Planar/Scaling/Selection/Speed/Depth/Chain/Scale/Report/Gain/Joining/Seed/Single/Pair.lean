module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.EnlargeCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Retain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Keep the magnetic estimate as well as the reserve at the same
exponent. The marked request uses the former directly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Filter NonGaussian
open Real (exp)
open Frontier.Letter.Physical (loss loss_nonneg)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m n R : ℕ} {η χ c b s ε : ℝ}

structure Terms (ν : ProbabilityMeasure (SpinConfiguration 2)) (r₀ R : ℕ) (s b χ c : ℝ) : Prop where
  raw : ∃ H z, Frontier.Price ν r₀ H z ∧
    exp (-(b*R)) ≤ exp (-H) ∧ 4*((R:ℝ)^s/2) ≤ z
  fixed : ∀ {l r : ℝ}, 0 < l → 0 < r → ∀ M W V : ℕ, ∃ N,
    Grant ν r₀ (Frontier.Letter.Physical.loss c) χ (exp (-(b*R))) (gain R s) l r M W V N

theorem terms (hν : IsFreeBoundaryState betaChi ν) :
    ∃ r₀ : ℕ, ∃ s ∈ Set.Ioo (0:ℝ) 1, ∀ {b χ c : ℝ}, 0 < b → χ ∈ Set.Ioc (0:ℝ) 1 →
      0 < c → ∀ᶠ R : ℕ in atTop, Terms ν r₀ R s b χ c := by
  obtain ⟨r₀,s,hs,h⟩ := Frontier.priced_scales hν
  refine ⟨r₀,s,hs,?_⟩
  intro b χ c hb hx hc
  have hd := loss_nonneg hc.le
  filter_upwards [h hb hx.1 hd,eventually_gt_atTop 0] with R hR hpos
  obtain ⟨H,z,hp,he,hz,ht⟩ := hR
  have hu := (le_add_of_nonneg_right (Real.exp_pos _).le).trans he
  refine ⟨⟨H,z,hp,hu,hz⟩,?_⟩
  intro l r hl hr M W V
  have ha : 0 < (R:ℝ)^s/2 := by positivity
  have hq := Real.exp_pos (-((R:ℝ)^s/2))
  have hq' := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  obtain ⟨N,hN⟩ := Frontier.enough_depth hq hq' (div_pos hr hl) M W V
  refine ⟨N,?_⟩
  intro B U T Y _ _ _ _ _ m d A _ L P θ f C h₁ h₂ h₃ h₄ h₅ h₆ h₇
  subst M W l r
  exact ⟨A.tilt.reserve A.base hq hq'.le V h₆ (hN _ h₅),
    h₇.deep hp hu hz,
    h₇.sparse hp (Real.exp_pos _).le he ha.le hd hx.1.le hx.2 ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end

/-! A retained crossing at the wider radius is long enough to pay
for the entire physical chart. The dyadic height gain already
covers the fixed thinning factor. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout)
open Layer.Issue (source)
variable {m n N R k v last ℓ : ℕ} {L : Layout m} {o : Space}
    {σ : Layer.Sensor L} {α δ β : ℝ}
    {I : Finset (Query L n ℓ N v R o)}

theorem length_gain (n R k : ℕ) :
    4*39304*Lattice.span R (ranks n R) k ≤
      Lattice.span (8*R:ℕ) (ranks n (8*R)) (k+120) := by
  have hr : (ranks n R:ℝ) ≤ ranks n (8*R) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have he : (4*39304:ℝ) ≤ 256^(120:ℕ) :=
    le_trans (by norm_num : (4*39304:ℝ) ≤ 256^3) (pow_le_pow_right₀ (by norm_num) (by decide))
  unfold Lattice.span
  rw [show k+120+1 = k+1+120 by omega,pow_add _ (k+1) 120]
  calc
    _ = 3*(ranks n R:ℝ)*(5000*R)*(256^(k+1)*(4*39304)) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show R ≤ 8*R by omega)) (by norm_num))
        (by positivity) (by positivity)) (mul_le_mul_of_nonneg_left he (by positivity))
      (by positivity) (by positivity)

theorem length_paid {r H : ℝ} (hr : 0 < r) (hw : 4*39304*r ≤ H) {i j : ℕ}
    (hk : i ≤ j*39304) (ht : wideLength v r + 1 ≤ i) : (v:ℝ) ≤ 512*H*j := by
  have he := Nat.cast_le (α := ℝ) |>.mpr ht
  rw [Nat.cast_add,Nat.cast_one] at he
  have hu := (wide_rate (Nat.cast_nonneg _) hr).1.trans he
  rw [one_div,inv_mul_eq_div,div_le_iff₀' (by positivity)] at hu
  have hh : (i:ℝ) ≤ j*39304 := by exact_mod_cast hk
  refine hu.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_)
  have hu' : 39304*r ≤ H := by linarith only [hw,hr]
  linarith only [mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg (α := ℝ) j)]

theorem financed (g : Scene L ℓ N v R o σ) (c : Choice R (ranks n R) k α δ β)
    (mask : Issue L n → Prop) (hv : 512*Lattice.span R (ranks n R) k ≤ v)
    (hc : (v:ℝ) ≤ 512*Lattice.span R (ranks n R) k*I.card)
    (h : Frontier.Batch (course (folder c g.positive g.raised mask) 1 last) 0 I) :
    Frontier.Batch (Lattice.plan (folder c g.positive g.raised mask) 1 last v) 0 I := by
  let M := g.mesh mask
  have hz (i : Query L n ℓ N v R o) : dist o (M.center i) ≤ (v:ℝ)+10*R :=
    i.property.2.trans (Scene.scope_le v R (size_pos ..))
  have hh (i) : M.width i ≤ R :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) (g.small i.property.1)
  refine LocalList.batch ⟨?_,fun _ => hc⟩ h
  intro i _ j _
  rw [ite_eq_left rfl]
  change dist (M.center i) (M.center j) + M.width i + M.width j ≤ 3*(v:ℝ)
  have hi := hz i
  rw [dist_comm] at hi
  linarith only [hi,hz j,hh i,hh j,hv,c.wide,Nat.cast_nonneg (α := ℝ) R,
    dist_triangle (M.center i) o (M.center j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end

/-! The first sweep and its enlarged renewal use the same dyadic
index, with a shift by three for the latter. Fix both before
specifying a window or the number of layers. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Filter NonGaussian
open Real (exp)
open Frontier.Letter.Physical (loss loss_nonneg)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m n R : ℕ} {η χ c b s ε : ℝ}

structure Pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (m n : ℕ) (η χ c : ℝ) where
  R : ℕ
  k : ℕ
  α : ℝ
  menu : Menu ν m n η χ c
  radius : menu.R = 8*R
  height : menu.m₀ = k+120
  large : 100 ≤ R
  positive : 0 < menu.s
  enough : 39304 ≤ (R:ℝ)^(menu.s/2)
  step : Choice R (ranks n R) k α (menu.s/2) menu.b
  clean : Clean ν η R menu.error
  raw : ∃ H z, Frontier.Price ν menu.r₀ H z ∧
    menu.error ≤ exp (-H) ∧ 4*((menu.R:ℝ)^menu.s/2) ≤ z

theorem pair (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ {η : ℝ}, η ≤ δ → ∀ m n : ℕ, 0 < m →
    ∀ {χ c : ℝ}, χ ∈ Set.Ioc (0:ℝ) 1 → 0 < c → Nonempty (Pair ν m n η χ c) := by
  obtain ⟨δ,b,hδ,hb,h⟩ := basic hν
  obtain ⟨r₀,s,hs,hu⟩ := terms hν
  refine ⟨δ,hδ,?_⟩
  intro η he m n hm χ c hx hc
  obtain ⟨α,_,h₁⟩ := Lattice.choose m n hm (half_pos hs.1) (by linarith only [hs.2]) b
  obtain ⟨α',_,h₂⟩ := Lattice.choose m n hm hs.1 hs.2.le b
  have ht : Tendsto (fun t : ℕ => (2:ℕ)^t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hf : Tendsto (fun t : ℕ => t+3) atTop atTop := tendsto_add_atTop_nat 3
  have hg : Tendsto (fun t : ℕ => 8*(2:ℕ)^t) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by decide)) ht
  obtain ⟨i,⟨h₀,_⟩,hd,ht',ha,hb',hh,hp⟩ :=
    (h₁.and ((hf.eventually h₂).and ((ht.eventually h).and
      ((hg.eventually (hu hb hx hc)).and ((hg.eventually (eventually_ge_atTop r₀)).and
        ((ht.eventually (eventually_ge_atTop 100)).and
          ((tendsto_natCast_atTop_atTop.comp ht).eventually (large hs.1)))))))).exists
  change Choice _ _ _ _ _ _ ∧ _ at hd
  rw [pow_add,show (2:ℕ)^3 = 8 by decide,Nat.mul_comm (2^i) 8] at hd
  obtain ⟨hj,d,hj',hl⟩ := hd
  obtain ⟨hclean,⟨hcharge⟩⟩ := ht' η he
  let g : Menu ν m n η χ c :=
    ⟨8*2^i,d,40*(i+3),r₀,s,α',b,hm,by omega,hb',hb,hx,hc,hcharge,hj,hj',hl,ha.fixed⟩
  exact ⟨⟨2^i,40*i,α,g,rfl,show 40*(i+3) = 40*i+120 by omega,hh,hs.1,hp,h₀,hclean,ha.raw⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
