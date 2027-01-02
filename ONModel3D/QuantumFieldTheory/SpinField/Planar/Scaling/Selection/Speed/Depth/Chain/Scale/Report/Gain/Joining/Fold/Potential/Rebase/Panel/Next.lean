module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Panel.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Absolute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Previous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Mesh
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Read each signed coefficient row against a sparse test on the original set of sites. Charge the later visit at the previous scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Panel

open Finset PowerSeries WordJet
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Overlap.Interpolation (whole)
open scoped Classical

variable {k d n : ℕ} {C₀ D E r : ℝ}

open Reference MeasureTheory
open Meet.Reading (positive project Hilbert)
open Meet.Taylor (table)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment NormLE)
open Actual.Reverse (normAt)
open Magnetic.Word.Probe (Reads)
open Recovery.Letter (Word)
open Real (exp)
variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {x : X} {s u : ℕ} {S : Finset Site}

section

def row (U : ℤ → Expansion ℕ A X) (s : ℕ) (x : X) (S : Finset Site) (i : ℕ) :
    ((↥S → A) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ z, U 0 S z s i (fun _ => x) • LinearMap.proj z

theorem row_apply (U : ℤ → Expansion ℕ A X) (s : ℕ) (x : X) (i : ℕ) (g : (↥S → A) → ℝ) :
    row U s x S i g = ∑ z, U 0 S z s i (fun _ => x) * g z := by
  rw [row,LinearMap.sum_apply]
  rfl

theorem test (U : ℤ → Expansion ℕ A X) (s : ℕ) (x : X) (g : (↥S → A) → ℝ) (i : ℕ) :
    coeff i (Magnetic.Word.Profile.test U s 0 g x) = row U s x S i g := by
  rw [row_apply,Magnetic.Word.Profile.test,map_sum]
  exact sum_congr rfl fun _ _ => by
    rw [coeff_C_mul,Magnetic.Word.Profile.ray,coeff_mk,mul_comm]

theorem cauchy {Ω : Type} [Fintype Ω] {p f g : Ω → ℝ}
    (hp : ∀ z, 0 ≤ p z) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hf : ∑ z, p z * |f z|^2 ≤ D^2) (hg : ∑ z, p z * |g z|^2 ≤ E^2) :
    |∑ z, p z * f z * g z| ≤ D*E := by
  let H (a : Ω → ℝ) (z : Ω) := Real.sqrt (p z) * a z
  have he (a : Ω → ℝ) (z : Ω) : H a z ^2 = p z * |a z|^2 := by
    unfold H
    rw [mul_pow,Real.sq_sqrt (hp _),sq_abs]
  have hh (z : Ω) : p z * f z * g z = H f z * H g z := by
    unfold H
    rw [mul_mul_mul_comm (Real.sqrt _),← sq,Real.sq_sqrt (hp _),mul_assoc]
  refine (pow_le_pow_iff_left₀ (abs_nonneg _) (mul_nonneg hD hE) (by decide : (2:ℕ) ≠ 0)).mp ?_
  rw [sq_abs,mul_pow]
  simp_rw [hh]
  refine (sum_mul_sq_le_sq_mul_sq univ (H f) (H g)).trans ?_
  simp_rw [he]
  exact mul_le_mul hf hg (sum_nonneg fun z _ => mul_nonneg (hp z) (sq_nonneg _)) (sq_nonneg _)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {hp : ∀ L x, 0 < entries p L x} {f : (↥S → A) → ℝ}

theorem dual (hu : Reads (entries p S) U s 0) (hD : 0 ≤ D)
    (hv : Toll.moment p (Magnetic.Word.Route.point (id : (↥S → A) → ↥S → A)) U s 0 x k 2 ≤ D^2)
    (hf : Moment (table p hp S) 2 E f) : |row U s x S k f| ≤ D*E := by
  let P := Magnetic.Word.Route.point (id : (↥S → A) → ↥S → A)
  have he (z : ↥S → A) : Latent.outcome p P z = entries p S z := by
    simp [Latent.outcome,P,Magnetic.Word.Route.point,mul_ite]
  let F := fun z => coeff k (Latent.density P U s 0 x z)
  have ht (z : ↥S → A) : entries p S z * F z = U 0 S z s k (fun _ => x) := by
    unfold F
    rw [← he,Toll.weighted hu (hp S),Toll.evaluate_eq]
    simp [P,Magnetic.Word.Route.point,ite_mul]
  change ∑ z, Latent.outcome p P z * |F z|^2 ≤ D^2 at hv
  simp_rw [he] at hv
  rw [row_apply]
  simp_rw [← ht]
  exact cauchy (g := f) (fun z => (hp S z).le) hD hf.nonneg hv hf.bound

end

section

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {hp : ∀ L x, 0 < entries p L x}
    {R : ℕ → ((↥S → A) → ℝ) →ₗ[ℝ] ℝ}
    {w : ℝ} {M : ℕ} {h : box u ⊆ S}

def Acts (hp : ∀ L x, 0 < entries p L x) (S : Finset Site)
    (R : ℕ → ((↥S → A) → ℝ) →ₗ[ℝ] ℝ) (k : ℕ) (D r : ℝ) : Prop :=
  ∀ i ≤ k, ∀ E : ℝ, ∀ f, Moment (table p hp S) 2 E f → |R i f| ≤ D*r^i*E

theorem project_moment (hp : ∀ L x, 0 < entries p L x) (h : box u ⊆ S)
    {v : Word A u → ℝ} (hv : normAt p 2 v ≤ D) :
    Moment (table p hp S) 2 D (v ∘ project h) := by
  have ht : NormLE p 2 D ((Hilbert.tests p).expand (box u) v) :=
    ⟨Chain.Scale.Report.Gain.Carrier.Transport.expand_memLp ..,hv⟩
  rw [Meet.Reading.Tests.expand_refine _ h] at ht
  exact ht.word (by decide) hp

theorem Acts.cost (hr : Acts hp S R k D r) (h : box u ⊆ S)
    {v : Word A u → ℝ} (hv : normAt p 2 v ≤ E)
    {f : (↥S → A) → ℝ} (hf : ∀ z, |f z| ≤ 1) (hd : d ≤ k) :
    |R d ((v ∘ project h)*f)| ≤ D*r^d*E := by
  have hu := (project_moment hp h hv).mul zero_le_one hf
  rw [one_mul] at hu
  rw [mul_comm (v ∘ project h)]
  exact hr d hd _ _ hu

theorem Acts.tested (hR : Acts hp S R k D r) (h : box u ⊆ S)
    (hD : 0 ≤ D) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {v : Word A u → ℝ} (hv : normAt p 2 v ≤ E) :
    Tested (total R k) (v ∘ project h) (count k*(D*E)) := by
  have hE := (Reverse.normAt_nonneg ..).trans hv
  intro f hf
  rw [total_apply]
  refine bound le_rfl (by positivity) fun j hj => (hR.cost h hv hf hj).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hD (pow_le_one₀ hr hr')) hE

theorem Acts.priced (hR : Acts hp S R k D r) (h : box u ⊆ S)
    (hD : 1 ≤ D) (hr : 0 ≤ r) {g : Word A u → Direction}
    (hg : ∀ i ≤ k, normAt p 2 (fun z => coeff i (g z)) ≤ D*r^i) :
    Priced R (g ∘ project h) k (D^2) r := by
  have hD' := zero_le_one.trans hD
  constructor
  · intro f hf i hi
    refine (hR i hi 1 f (Moment.uniform _ _ zero_le_one hf)).trans ?_
    rw [mul_one,sq]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD' hD) (by positivity)
  intro f hf i hi j hj
  refine (hR.cost h (hg i hi) hf hj).trans_eq ?_
  rw [pow_add]
  ring

end

section

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {hp : ∀ L x, 0 < entries p L x}
    {R : ℕ → ((↥S → A) → ℝ) →ₗ[ℝ] ℝ}
    {w : ℕ → ℝ} {M : ℕ} {h : box u ⊆ S}

open Filter Asymptotics
open Meet (PositiveScale window)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer (sparse_price)
variable [Nonempty A] {m b q : ℕ} {K : Channel (width m) A}
    {l : Filter ℕ} {A₀ : ℕ → ℝ} {T : ℕ → ℕ} {z : ℕ → ℤ → Letters A}

section

def Region (w : ℕ → ℝ) (b q s : ℕ) (S : Finset Site) :=
  S ⊆ box ⌈exp (b*window w s)⌉₊ ∧ (S.card:ℝ) ≤ window w s^q

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem row_scale (U : ℤ → Expansion ℕ A X) (s : ℕ) (x : X) (a : ℝ) (i : ℕ)
    (f : (↥S → A) → ℝ) :
    row U s (a • x) S i f = a^i * row U s x S i f := by
  rw [row_apply,row_apply,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [(U 0 S z s i).map_smul_univ (fun _ => a) (fun _ => x)]
  simp only [prod_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_assoc]

theorem sparse (hw : PositiveScale l w) (hT : Meet.Weight.Room l w A₀ T)
    (hu : Magnetic.Word.Trace.Source l T K z U) (hm : 1 ≤ m) (hc : Meet.Mixing.Interior K)
    (b q k : ℕ) (hD : 0 < D) :
    ∀ᶠ s in l, ∀ S, Region w b q s S → ∀ x, ‖x‖ ≤ D*w s →
      Acts (hu.positive s 0) S (row U s x S) k (w s)⁻¹ (D*w s) := by
  have ht := (eventually_all_finset (range (k+1))).mpr fun i _ =>
    sparse_price hw hT hu hm hc b q i 2 one_pos
  filter_upwards [ht,hw.pos,hw.large,
    Actual.Residual.absorb_nat hw (by decide : 0 < 1) (exp 1)]
    with s ht hs hl he S hr x hx i hi E f hf
  let y := (D*w s)⁻¹ • x
  have hy : ‖y‖ ≤ 1 := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (D*w s)⁻¹),
      inv_mul_le_iff₀ (by positivity),mul_one]
    exact hx
  let F := Magnetic.Word.Route.point (id : (↥S → A) → ↥S → A)
  have ha := ht i (mem_range_succ_iff.mpr hi) 0 (by
    simp only [Int.natAbs_zero,Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hl)) S hr.1 hr.2
    F.mass ⟨F.nonneg,F.one⟩ y hy
  have hb := Toll.upper (hu.reads s 0 S) ha
  have hg : exp (1*window w s) ≤ (w s)⁻¹^2 := by
    rw [pow_one,pow_zero] at he
    rw [one_mul,window,Real.exp_sub,Real.exp_log hs,sq,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by rw [← one_div, le_div_iff₀ hs]; exact he) (inv_pos.mpr hs).le
  have hv := dual (hu.reads s 0 S) (inv_pos.mpr hs).le (hb.trans hg) hf
  have h₁ := row_scale U s y (D*w s) i f
  rw [show (D*w s) • y = x from smul_inv_smul₀ (by positivity) x] at h₁
  rw [h₁,abs_mul,abs_of_pos (pow_pos (mul_pos hD hs) _),mul_comm (w s)⁻¹,mul_assoc]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

end

section

open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney (next_time)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer (pred_tendsto)

def previous (w : ℕ → ℝ) (s : ℕ) := w (s-1)

theorem previous_positive (hw : PositiveScale l w) (hr : Depth.Reserve l w) :
    PositiveScale l (previous w) :=
  ⟨(pred_tendsto hw hr).eventually hw.pos,hw.zero.comp (pred_tendsto hw hr)⟩

theorem previous_room (hw : PositiveScale l w) (hr : Depth.Reserve l w)
    (hn : (fun s => w (s+1)) =O[l] w) (hT : Meet.Weight.Room l w A₀ T) :
    Meet.Weight.Room l (previous w) A₀ T := by
  have hh : w =O[l] previous w := by
    obtain ⟨C,hC,h⟩ := hn.exists_pos
    apply IsBigO.of_bound (C+1)
    filter_upwards [(pred_tendsto hw hr).eventually h.bound] with s hs
    cases s with
    | zero => exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_left hC.le)
    | succ s =>
      exact hs.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hx := previous_positive hw hr
  obtain ⟨C,hC,h⟩ := (Selection.Path.Move.window_bound hx hw hh).exists_pos
  refine ⟨fun B => ?_,hT.depths⟩
  obtain ⟨b,hb⟩ := exists_nat_ge (B*C)
  filter_upwards [hx.large,hw.large,h.bound,hT.graphs b] with s hs ht he h₀
  rw [Real.norm_of_nonneg (zero_le_one.trans hs),Real.norm_of_nonneg (zero_le_one.trans ht)] at he
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg B)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb (zero_le_one.trans ht)).trans h₀

theorem later (hw : PositiveScale l w) (hr : Depth.Reserve l w)
    (hn : (fun s => w (s+1)) =O[l] w) (hT : Meet.Weight.Room l w A₀ T)
    (hu : Magnetic.Word.Trace.Source l T K z U) (hm : 1 ≤ m) (hc : Meet.Mixing.Interior K)
    (b q k : ℕ) (hD : 0 < D) :
    ∀ᶠ s in l, ∀ S, Region w b q s S → ∀ x, ‖x‖ ≤ D*w s →
      Acts (hu.positive (s+1) 0) S (row U (s+1) x S) k (w s)⁻¹ (D*w s) :=
  (next_time hw hr).eventually (sparse (previous_positive hw hr)
    (previous_room hw hr hn hT) hu hm hc b q k hD)

end

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Panel
end
