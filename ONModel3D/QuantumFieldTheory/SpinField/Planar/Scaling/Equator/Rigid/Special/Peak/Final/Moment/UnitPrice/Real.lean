module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Scope
import Mathlib.Tactic.Linarith

/-! The two real tests use different radii so the distant-direction gain survives interpolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable (h : Ready F S w M a q p D l m e A E X K C α β n)
    (u : Range 1 ρ L c x m) (s : Shape 1 ρ L c ω)

namespace Ready
include h

include u s

theorem long_range (hg : Test 1 x g) (hn : 0 ≤ g) (ht : t ∈ Icc (0:ℝ) 1)
    (hj : Suitable F 1 c J) (i : Fin 3) :
    |reading F w a (affine (profile F w ω) (Chart.tail L c x • g) t) ω J i -
      reading F w a (profile F w ω) ω J i| ≤
        (light K C p ρ L)^160*depth c^(-3-β) := by
  have hu := h.direct _ _ _ _ u ω g s hg hn
  have h₀ := hu 0 ⟨le_rfl,zero_le_one⟩
  rw [affine,zero_smul,add_zero] at h₀
  have hx := (h.outer_size u).1
  have hi := Chart.ceiling_one h.packet.budget u.unit h.packet.exponent
  refine Distance.variation h.positive (h.start.trans hx) hi
    (h.outer_size u).2 h.holder h₀ (hu t ht) hj i ?_
  intro hd
  have hh := (Chart.tail_mem u.size c x)
  have hm := h.scope u s (hg.shrink ⟨hh.1.le,hh.2⟩) (smul_nonneg hh.1.le hn)
    hx hd.le (h.region u).2.2.2
  exact hm.rough (le_self_pow₀ (h.one.trans hx) (by norm_num)) hj ht i

theorem far (hg : Test 1 x g) (hn : 0 ≤ g) (ht : t ∈ Icc (0:ℝ) 1)
    (hj : Suitable F 1 c J) (i : Fin 3) (he : medium K C L c ≤ depth x) :
    |reading F w a (affine (profile F w ω) g t) ω J i -
      reading F w a (profile F w ω) ω J i| ≤
        safe K C p ρ L c ^ 77 + 2*Small K C ρ L c x := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h.region u
  have hs := h.scope u s hg hn ((h.outer_size u).1.trans h₂) (h₀.trans h₁) (h₃.trans h₂)
  have hb := hs.rough le_rfl hj ht i
  have hJ : ∀ z, |J z| ≤ 1 :=
    fun z => hj.elim (fun h => h.bound z) (fun h => (h z).trans (min_le_left ..))
  have hh (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :=
    h.outer _ _ _ _ u ω g s hg hn v hv _ h₁ J hJ i he
  have hx := hh 0 ⟨le_rfl,zero_le_one⟩
  rw [affine,zero_smul,add_zero] at hx
  let R := safe K C p ρ L c
  rw [Distance.allocation F w a (affine _ _ _) ω J i R,
    Distance.allocation F w a (profile _ _ _) ω J i R,add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add hb
    ((abs_sub ..).trans ((add_le_add (hh t ht) hx).trans_eq (two_mul _).symm)))

end Ready
end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
