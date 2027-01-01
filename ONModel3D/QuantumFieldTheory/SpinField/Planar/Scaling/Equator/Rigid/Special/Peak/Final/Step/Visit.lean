module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rates
import Mathlib.Tactic.Linarith

/-! Late observations can be combined and can be moved to
the following step with a loss of one in interior depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Peak Peak.Curvature Peak.Exchange
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

namespace Scene

variable {s : Scene hν hS hp} {z : Sample} {r : Rates} {δ C₀ γ : ℝ}
    {f : ℝ → ℝ → ℕ → ℝ → ℝ}

def Late (s : Scene hν hS hp) (A : Sample → Prop) : Prop :=
  ∃ N : ℝ, ∃ η > (0:ℝ), ∀ z, s.Valid z → N ≤ z.depth → z.ν ≤ η → A z

namespace Late

variable {A B : Sample → Prop}

theorem and (h : s.Late A) (k : s.Late B) : s.Late (fun z => A z ∧ B z) := by
  obtain ⟨a,u,hu,ha⟩ := h
  obtain ⟨b,v,hv,hb⟩ := k
  exact ⟨max a b,min u v,lt_min hu hv,fun z hz hd he =>
    ⟨ha z hz ((le_max_left ..).trans hd) (he.trans (min_le_left ..)),
     hb z hz ((le_max_right ..).trans hd) (he.trans (min_le_right ..))⟩⟩

theorem mono (h : s.Late A) (k : ∀ z, s.Valid z → A z → B z) : s.Late B := by
  obtain ⟨N,η,hη,ha⟩ := h
  exact ⟨N,η,hη,fun z hz hd he => k z hz (ha z hz hd he)⟩

theorem depth (s : Scene hν hS hp) (N : ℝ) : s.Late (fun z => N ≤ z.depth) :=
  ⟨N,1,one_pos,fun _ _ h _ => h⟩

theorem advance (h : s.Late A) : s.Late (fun z => A {z with j := z.j+1}) := by
  obtain ⟨N,η,hη,ha⟩ := h
  refine ⟨N+1,η,hη,fun z hz hd he => ha {z with j := z.j+1} hz ?_ he⟩
  obtain ⟨hL,hl,hr⟩ := show N+1 ≤ z.L ∧ N+1 ≤ (z.j:ℝ)-z.L ∧
      N+1 ≤ z.R - (z.j+1:ℕ) from by simpa only [Sample.depth,le_min_iff] using hd
  simp only [Sample.depth,Nat.cast_add,Nat.cast_one,le_min_iff] at hr ⊢
  exact ⟨by linarith only [hL],by linarith only [hl],by linarith only [hr]⟩

end Late

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
