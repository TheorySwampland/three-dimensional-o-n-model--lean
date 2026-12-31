module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Clearance.Travel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! One angular slit per local readout. The width parameter for
the cone remains fixed while the marked patches lose only a
fixed power of the mesh width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clearance

open Set Metric Transverse
open scoped ComplexConjugate Topology Classical

variable {p q c x y z u v : ℂ} {r s t d ρ ε a K R : ℝ}

variable {i j : ℂ × ℝ} {L : Finset (ℂ × ℝ)} {n : ℕ}

variable {N : Set ℂ}
variable (w : Window L N c s a R ρ n)

open Read.Cut (Chart RoundAt)

def marks (L : Finset (ℂ × ℝ)) (c : ℂ) (ρ : ℝ) (N : Set ℂ) : Finset ℂ :=
  ((Finset.univ : Finset (↥L × Bool)).image
    (fun v => arc v.1.val.1 c v.1.val.2 v.2 ρ)).filter (· ∈ frontier N ∩ sphere c ρ)

include w

theorem Window.mem : z ∈ marks L c ρ N ↔ z ∈ frontier N ∧ dist z c = ρ := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun ⟨hz,ht⟩ => ?_⟩
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (w.cover hz)
  have hu := mul_pos w.fine.width w.fine.pos
  have he : |ρ-ρ| < a*s := by simpa using hu
  have hv := w.clear.sides hi (mem_sphere.mp h) (by rwa [ht]) he
  have hp : 0 < dist c i.1 := by linarith only [hu,hv.left,hv.upper]
  obtain ⟨h₁,h₂,h₃⟩ := hv.arc hu (side i.1 c z)
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(⟨i,hi⟩,side i.1 c z),
    Finset.mem_univ _,unique h₁ (mem_sphere.mp h) (h₂.trans ht.symm) (dist_pos.mp hp) h₃⟩,hz,ht⟩

theorem Window.count : (marks L c ρ N).card ≤ n*2 := by
  refine (Finset.card_filter_le ..).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
  exact Nat.mul_le_mul_right 2 w.family.count

theorem Window.round (hz : z ∈ marks L c ρ N) :
    RoundAt N z (100*s^12*(s/4)) := by
  obtain ⟨hf,ht⟩ := w.mem.mp hz
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (w.cover hf)
  have hs := w.fine.pos
  have hu : 100*s^12*(s/4) ≤ s^12 := by
    linarith only [pow_pos hs 12,mul_le_mul_of_nonneg_left w.fine.small (pow_pos hs 12).le]
  have hv : |dist z c-ρ| < a*s := by simpa [ht] using mul_pos w.fine.width hs
  have hl : s^12 ≤ i.2 := by linarith only [w.fine.lower,w.family.lower i hi,pow_pos hs 12]
  exact ⟨i.1,i.2,hu.trans hl,mem_sphere.mp h,w.simple hi (mem_sphere.mp h) hv hf (by positivity) hu⟩

def Window.crossing : Crossing N c (s/4) where
  radius := ρ
  mid := ⟨by linarith only [w.clear.mid.1],by linarith only [w.clear.mid.2]⟩
  margin := a*s
  thin := ⟨mul_pos w.fine.width w.fine.pos,by
    linarith only [mul_le_mul_of_nonneg_right w.fine.narrow w.fine.pos.le,w.fine.pos]⟩
  C := 8/a
  pos := div_pos (by norm_num) w.fine.width
  points := marks L c ρ N
  on := fun _ h => (w.mem.mp h).2
  near := by
    intro x hx hw
    obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (w.cover hx)
    obtain ⟨z,hz,ht,hd⟩ := w.travel hi (mem_sphere.mp he) hw hx
    exact ⟨z,w.mem.mpr ⟨hz,ht⟩,hd⟩
  patch := by
    intro z hz
    have hs := w.fine.pos
    exact (w.round hz).patch (by positivity)

def beta (a : ℝ) := a/10000

theorem Window.chart :
    ∃ g : Chart N c (s/4) (s^12) (n*2),
      1000*beta a*(1+g.cross.C) ≤ 1 ∧ 1000*beta a*(s/4) ≤ g.cross.margin := by
  have hs := w.fine.pos
  have ha := w.fine.width
  have h₁ : 1000*beta a*(1+8/a) ≤ 1 := by
    unfold beta
    field_simp
    linarith only [w.fine.narrow]
  have h₂ : 1000*beta a*(s/4) ≤ a*s := by
    unfold beta
    linarith only [mul_pos ha hs]
  refine ⟨⟨w.regular ▸ isOpen_interior,w.crossing,by positivity,?_,?_,
    w.count,?_,fun _ hz => w.round hz⟩,h₁,h₂⟩
  · change 1000*s^12*(1+8/a) ≤ 1
    have he : s^12 ≤ beta a := by
      unfold beta
      linarith only [ha,w.fine.thin,mul_le_mul_of_nonneg_left w.fine.small ha.le]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)).trans h₁
  · change 1000*s^12*(s/4) ≤ a*s
    linarith only [pow_pos hs 12,mul_le_mul_of_nonneg_left w.fine.small (pow_pos hs 12).le,w.fine.thin]
  intro x hx y hy hne
  obtain ⟨hx',hxc⟩ := w.mem.mp hx
  obtain ⟨hy',hyc⟩ := w.mem.mp hy
  refine le_trans ?_ (w.separated hx' hy' hxc hyc hne)
  linarith only [pow_pos hs 12,mul_le_mul_of_nonneg_left w.fine.small (pow_pos hs 12).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clearance
