module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Shape.Powers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Use the rounded grid on the two required table sizes at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Shape

open Filter Readout Stage
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical Topology

variable {K n i m M N B a b : ℕ} {j k : Fin (K^2+1)} {v : Parameters}
    {x : Grid K n} {g y u c d : ℝ}

open Real (log exp)
open Trace (Poly close_to_zero log_large)
open Recovery.Layer.Band.Tree (extent width_extent)

structure Ground (x : Grid K n) (g y u c d : ℝ) (m : ℕ) : Prop where
  localize : m+1 ≤ x.H
  ratio : 128 ≤ d^c*x.H
  short : ((x.H*x.span:ℕ):ℝ) ≤ d^(-g)
  space : x.H*x.span ≤ ⌊d^(-u)⌋₊
  gap : 2*(m+1) ≤ ⌊d^(-u)⌋₊
  first : ⌊d^(-y)⌋₊ ≤ radius d
  second : ⌊d^(-u)⌋₊ ≤ radius d
  cover : d^(-(1/30:ℝ)) ≤ ((2*radius d:ℕ):ℝ)

theorem ground (K n : ℕ) (hg : g ≤ 1/1000) (hy : y ≤ g) (hu : 0 < u) (hu' : u ≤ y)
    {m : ℝ → ℕ} (hm : Poly (fun d => (m d:ℝ))) :
    ∃ c ∈ Set.Ioc (0:ℝ) (1/100), ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ x : Grid K n, Ground x g y u c d (m d) := by
  obtain ⟨c,hc,ht⟩ := grid K n hu (by linarith only [hg,hy,hu']) hm
  refine ⟨c,hc,?_⟩
  filter_upwards [close_to_zero one_pos,ht] with d hd hh
  obtain ⟨x,hx,hr,hb⟩ := hh
  have hp {s t : ℝ} (h : s ≤ t) : d^(-s) ≤ d^(-t) :=
    Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2.le (neg_le_neg h)
  have ha := (Nat.cast_le.mpr hb).trans (Nat.floor_le (Real.rpow_nonneg hd.1.le _))
  have hN : y ≤ 1/30 := by linarith only [hg,hy]
  refine ⟨x,hx,hr,ha.trans (hp (hu'.trans hy)),hb,?_,Nat.floor_mono (hp hN),
    Nat.floor_mono (hp (hu'.trans hN)),?_⟩
  · let j : Fin (K^2+1) := ⟨0,Nat.succ_pos _⟩
    have hs := x.high.trans ((x.base j).trans ((x.inside 0 j).trans (x.bound 0 j)))
    have h₁ := x.wide hx
    rw [Grid.small,sq] at h₁
    exact h₁.trans ((Nat.mul_le_mul_left _ hs).trans hb)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact floor_double (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd.1 hd.2.le (by norm_num))

theorem Ground.board (h : Ground x v.g y u v.c v.d m) (hn : v.n = 4*radius v.d)
    (hl : v.d^(-(1/5000:ℝ)) ≤ width M) (hw : (width M:ℝ) ≤ v.d^(-(1/2500:ℝ))) :
    Board x v m M (radius v.d) :=
  ⟨h.localize,h.ratio,h.short,h.space.trans h.second,hn,h.cover,hl,hw⟩

theorem Ground.region (h : Ground x v.g y u v.c v.d m) (ζ : ℝ)
    (h' : Board x v m M (radius v.d)) :
    Region v m (x.level v.g ζ n) ⌊v.d^(-y)⌋₊ (⌊v.d^(-y)⌋₊ + 2*⌊v.d^(-u)⌋₊)
      (⌊v.d^(-y)⌋₊ + 4*⌊v.d^(-u)⌋₊) :=
  h'.region ζ h.first h.second h.space

end Shape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
