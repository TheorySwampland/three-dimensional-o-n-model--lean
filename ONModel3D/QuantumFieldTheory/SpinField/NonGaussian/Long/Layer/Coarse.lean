module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Layer.Relax

/-! When the endpoint changes within one shell the earlier, coarser test still holds. The first arrival for the new test is no later than the original arrival. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
namespace Layer

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I}

theorem site_inside {r : ℝ} : Inside (point b) r (point y) ↔ dist y b ≤ r := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := QFTInfra.LatticeMaximalCorrelation.exists_dist_eq_coord y b
    rw [hi]
    exact h i
  intro h i
  simpa only [Int.dist_eq] using! (dist_le_pi_dist y b i).trans h

theorem site_le (y b : Site) : dist y b ≤ ‖point y-point b‖ := by
  refine site_inside.mp fun i => ?_
  exact abs_coord_le (point y-point b) i

theorem point_le (y b : Site) : ‖point y-point b‖ ≤ 2 * dist y b :=
  Inside.norm_sub (site_inside.mpr le_rfl)

theorem fine.pos (hp : p.Valid) (hf : p.fine h) : 0 < h := by
  by_contra! hn
  rw [fine,show h = 0 by omega,pow_zero] at hf
  linarith only [hf,hp.large]

theorem fine.mono (hf : p.fine h) (hh : h ≤ j) : p.fine j := le_trans hf (dyadic_le hh)

theorem near.move (hb : p.near j b) (hr : 2*p.size j ≤ p.size h)
    (hy : dist y b ≤ p.size h/2) : p.near h y := by
  exact (Inside.trans hb (site_inside.mpr hy)).mono (by linarith only [hr])

theorem hit.move (hp : p.Valid) (hz : p.hit j b z) (hr : 2*p.size j ≤ p.size h)
    (hy : dist y b ≤ p.size h/2) : p.hit h y z := by
  refine ((site_inside.mpr hy).symm.trans hz).mono ?_
  have hk : 0 ≤ p.K+4 := by linarith only [hp.large]
  linarith only [mul_le_mul_of_nonneg_left hr hk,
    mul_le_mul_of_nonneg_right hp.large (p.size_pos h).le,p.size_pos h]

theorem safe.move (hp : p.Valid) (hj : j ≤ p.k) (hh : h ≤ j) (hb : p.near j b)
    (hr : 2*p.size j ≤ p.size h) (hy : dist y b ≤ p.size h/2)
    (hz : p.safe j ω b z) : p.safe h ω y z := by
  intro hx
  have h₀ := p.size_pos 0
  have h₁ : ‖point z-p.origin‖ ≤ 16*p.size 0 := hx.norm_sub.trans_eq (by ring)
  have hu := hp.difference hh hj ω h₁
  have hv := hp.difference hh hj ω (x := point b) (by linarith only [hb.bound,h₀])
  have ht := hp.lip (hh.trans hj) ω (x := point b) (y := point y)
    (by linarith only [hb.bound,h₀]) (by linarith only [(hb.move hr hy).bound,h₀])
  have hd : ‖point b - point y‖ ≤ p.size h := by
    rw [norm_sub_rev]
    linarith only [point_le y b,hy]
  have ha := ht.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have hg := norm_nonneg (p.gradient ω)
  linarith only [(abs_le.mp hu).1,(abs_le.mp hv).2,(abs_le.mp ha).2,hz hx,
    mul_le_mul_of_nonneg_right hr hg,mul_nonneg (p.size_pos h).le hg]

theorem Valid.retain (hp : p.Valid) (hj : j ≤ p.k) (ht : t ≤ j)
    (he : ω ∈ p.event loc j b w) (hy : dist y b ≤ 4*p.size t) :
    ω ∈ p.event loc (t-4) y w := by
  intro hf
  have hh := fine.pos hp hf
  have hd : p.size (t-4) = 16 * p.size t := by
    rw [ratio (Nat.sub_le t 4) (ht.trans (hj.trans hp.le)),show t-(t-4)=4 by omega]
    norm_num
  have hh' := (Nat.sub_le t 4).trans ht
  obtain ⟨hb,hw⟩ := he (hf.mono hh')
  have hr : 2*p.size j ≤ p.size (t-4) := by
    linarith only [hd,p.antitone ht,p.size_pos t]
  have hdist : dist y b ≤ p.size (t-4)/2 := by linarith only [hd,hy,p.size_pos t]
  exact ⟨hb.move hr hdist,First.weaken hw (fun _ h => hit.move hp h hr hdist)
    (fun _ h => safe.move hp hj hh' hb hr hdist h)⟩

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
