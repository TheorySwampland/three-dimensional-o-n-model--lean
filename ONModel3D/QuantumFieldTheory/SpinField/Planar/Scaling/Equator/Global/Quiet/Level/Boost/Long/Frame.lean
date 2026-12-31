module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Face
import Mathlib.Tactic.Linarith

/-! A smaller rectangle leaves room to translate its closed upper
part vertically into the open box. The lower part is kept as the
initial condition for the aperture sweep. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Set Filter
open Refined.Cell (Seam rim_inter)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {c a s w : ℝ}

def room (c a s : ℝ) := box c (a+3*s/4) (-(3*s/4)) (3*s/4)

theorem opened (c a s : ℝ) : IsOpen (room c a s) := box_open _ _ _ _

theorem bounded (c a s : ℝ) : Bornology.IsBounded (room c a s) := box_bounded _ _ _ _

theorem occupied (c : ℝ) (ha : 0 < a) (hs : 0 < s) : (room c a s).Nonempty :=
  ⟨(c:ℂ),by simp only [room,box,mem_ofPred_eq,Complex.ofReal_re,Complex.ofReal_im,sub_self,
      abs_zero]; exact ⟨by linarith,by linarith,by linarith⟩⟩

theorem top_occupied (c : ℝ) (ha : 0 < a) (hs : 0 < s) : (box c (a+s) 0 s).Nonempty :=
  ⟨⟨c,s/2⟩,by simp only [box,mem_ofPred_eq,sub_self,abs_zero]; exact ⟨by linarith,by linarith,by linarith⟩⟩

theorem push (c a : ℝ) (hs : 0 < s) :
    Pivot.Push {z : ℂ | z.im < 0} (room c a s) (box c (a+s) 0 s) := by
  refine ⟨Complex.I,?_⟩
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show 0 < s/4 by linarith)).filter_mono nhdsWithin_le_nhds]
    with t ht hu z hz hn
  have hx : |z.re-c| ≤ a+3*s/4 :=
    closure_minimal (show room c a s ⊆ {z : ℂ | |z.re-c| ≤ a+3*s/4} from fun _ h => h.1.le)
      (isClosed_le (Complex.continuous_re.sub continuous_const).abs continuous_const) hz
  have hy : z.im ≤ 3*s/4 :=
    closure_minimal (show room c a s ⊆ {z : ℂ | z.im ≤ 3*s/4} from fun _ h => h.2.2.le)
      (isClosed_le Complex.continuous_im continuous_const) hz
  change ¬ z.im < 0 at hn
  change 0 < t at ht
  simp only [box,mem_ofPred_eq,Complex.add_re,Complex.add_im,Complex.smul_re,smul_eq_mul,
    Complex.smul_im,Complex.I_re,Complex.I_im,mul_zero,add_zero,mul_one]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem rim (m : Seamless (planeNet G.net)) (hr : Corner.Rotations G ξ)
    (c a l s : ℝ) : Seam (planeNet G.net) (frontier (box c a l s)) := by
  change Seam (planeNet G.net) (frontier ({z : ℂ | |z.re-c| < a} ∩
    ({z : ℂ | l < z.im} ∩ {z : ℂ | z.im < s})))
  have hx := (Biarc.line_re m hr (c+a)).union (Biarc.line_re m hr (c-a))
  refine rim_inter m (hx.mono m ?_ isClosed_frontier) (rim_inter m
    ((Biarc.line_im m hr l).mono m ?_ isClosed_frontier)
    ((Biarc.line_im m hr s).mono m ?_ isClosed_frontier))
  · intro z hz
    have he : |z.re-c| = a := frontier_lt_subset_eq
      (Complex.continuous_re.sub continuous_const).abs continuous_const hz
    rcases le_total 0 (z.re-c) with h|h
    · rw [abs_of_nonneg h] at he
      exact .inl (show z.re = c+a by linarith)
    rw [abs_of_nonpos h] at he
    exact .inr (show z.re = c-a by linarith)
  · intro z hz
    exact (show l = z.im from frontier_lt_subset_eq continuous_const Complex.continuous_im hz).symm
  exact frontier_lt_subset_eq Complex.continuous_im continuous_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
