module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Four
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Both sides can be paid at the same price. The local
thickness is sixteen times the small boost parameter times the
original thickness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Loop.Time
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Thin (Advance)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : H} {V U : Motion H} {A B : Set ℂ}
    {τ : ℕ → ℝ} {ℱ : Filter Light.Index}

local notation "𝓜" => planeNet G.net

variable {l δ C b d K : ℝ} {k : ℝ≥0∞}

theorem relax {P Q Z : VonNeumannAlgebra H} (h : Advance X P Q Z k)
    {e : ℝ≥0∞} (he : k ≤ e) : Advance X P Q Z e :=
  ⟨h.mono,h.apart,fun a => (h.out a).trans he,fun a => (h.inward a).trans he⟩

def cost (C a r h : ℝ) := C*(1+a/r)*(h/r)^2*log (exp 1*r/h^2)

theorem price (g : Scale c a r u h) (p : Long X 𝓜 l δ C) (hC : 0 ≤ C)
    (ha : a ≤ l) (hd : u ≤ δ) (h₁ : 100*r ≤ s) (h₂ : s ≤ l) :
    fee X 𝓜 c a s (16*u*h) ≤ ENNReal.ofReal (cost C a r h) := by
  have hr := g.margin.1
  have hp := g.pos
  have hu := g.tilt.1
  have hδ := hu.trans_le hd
  have hs : 0 < s := by linarith only [hr,h₁]
  have ht : 16*u*h ≤ δ*s := by
    rw [mul_assoc]
    have he := mul_le_mul hd g.thin.le hp.le hδ.le
    linarith only [he,mul_le_mul_of_nonneg_left h₁ hδ.le,mul_pos hδ hr]
  refine (p c g.center a ⟨g.radius.1,ha⟩ s ⟨hs,h₂⟩ (16*u*h) ⟨by positivity,ht⟩).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hm : 1 ≤ exp 1 / (16*u*h) := (one_le_div (by positivity)).mpr
    ((g.cost.le.trans (g.margin.2.trans (by norm_num))).trans (one_le_exp_iff.mpr zero_le_one))
  have hlog : log (exp 1/(16*u*h)) ≤ log (exp 1*r/h^2) := by
    refine log_le_log (by positivity) ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
    rw [g.relation]
    linarith only [show 0 ≤ exp 1*u^2*r^2 by positivity]
  have hw : 16*u*h/s ≤ (h/r)^2 := by
    rw [div_pow,div_le_div_iff₀ hs (by positivity),g.relation]
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (u*r)),
      show 0 ≤ u^2*r^3 by positivity]
  have hx := div_le_div_of_nonneg_left g.radius.1.le hr (show r ≤ s by linarith only [h₁,hr])
  have ha' := g.radius.1
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hx) hC)
    hw (by positivity) (by positivity)) hlog (log_nonneg hm) (by positivity)

theorem rate (q : Lower.Source G τ ℱ) (v : Vacuum X) (hp : Planes G X)
    (g : Scale c a r u h) (p : Long X 𝓜 l δ C) (hC : 0 ≤ C)
    (ha : a ≤ l) (hd : u ≤ δ) (hs : 10000*r ≤ l)
    (hd' : d ∈ Icc (3/2:ℝ) (5/2)) (hb : b ≤ 1/8) (he : a+b+20000*r ≤ |c-d|) :
    Rate G X c a d b h (ENNReal.ofReal (cost C a r h) + ENNReal.ofReal (cost C a r h)) := by
  obtain ⟨f⟩ := hp u h g.tilt.1 g.pos
  have hh : 100*r ≤ 10000*r := by linarith only [g.margin.1]
  intro A B ha' hb' hm hn
  refine relax (advance q v f g ha' hb' hm ?_) (add_le_add
    (price g p hC ha hd hh hs) (price g p hC ha hd le_rfl (hh.trans hs)))
  intro z hz
  obtain ⟨hl,hu⟩ := hn z hz
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hl
  refine ⟨hu,⟨by linarith only [h₁,hb,hd'.1],by linarith only [h₂,hb,hd'.2]⟩,?_⟩
  rw [abs_sub_comm z.re c]
  linarith only [abs_sub_le c z.re d,he,hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
