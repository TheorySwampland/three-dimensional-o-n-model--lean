module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Avg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Mark.Basic

/-!
# Interior geometry for a charged packet

Only unlike charges on the same replica need to be separated. A
mark in the next annulus can therefore occupy the same physical site on
the two replicas without requiring an additional separation estimate.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Filter NonGaussian QFTInfra.Foundation Scaling.Collision
open Scaling.Collision.Odd
open Scaling.Collision.Replica hiding pack
open Scaling.Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open Free (Legs)
open Gate (pack)
open scoped Topology

def back (A : List Site) : Legs := A.map (Prod.mk false)

theorem swap_pack (A : List Site) : Free.swap (pack A) = back A := by
  rw [Free.swap, pack, List.map_map]
  rfl

theorem swap_back (A : List Site) : Free.swap (back A) = pack A := by
  rw [Free.swap, back, List.map_map]
  rfl

structure Close (n : ℕ) (δ u : ℝ) (A B : List Site) : Prop where
  pos : 0 < u
  small : u ≤ δ
  plus : ∀ i ∈ A, Inside n δ i
  minus : ∀ i ∈ B, Inside n δ i
  cross : ∀ i ∈ A, ∀ j ∈ B, u / 4 ≤ dist (point n i) (point n j)

variable {n : ℕ} {δ ε u : ℝ} {A B X Y : List Site} {w : Site}

namespace Close

theorem mono (h : Close n δ u A B) (he : δ ≤ ε) : Close n ε u A B :=
  ⟨h.pos, h.small.trans he, fun i hi => (h.plus i hi).mono he,
    fun j hj => (h.minus j hj).mono he, h.cross⟩

theorem rev (h : Close n δ u A B) : Close n δ u B A :=
  ⟨h.pos,h.small,h.minus,h.plus,fun i hi j hj => by rw [dist_comm]; exact h.cross j hj i hi⟩

theorem sub (h : Close n δ u A B) (hp : X ⊆ A) (hn : Y ⊆ B) : Close n δ u X Y :=
  ⟨h.pos,h.small,fun i hi => h.plus i (hp hi),fun j hj => h.minus j (hn hj),
    fun i hi j hj => h.cross i (hp hi) j (hn hj)⟩

theorem clear (h : Close n δ u A B) : Clear n δ u (pack A) (pack B) := by
  refine ⟨h.pos,h.small,?_,?_,?_⟩
  · rintro _ hi
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
    exact h.plus k hk
  · rintro _ hi
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
    exact h.minus k hk
  intro i hi j hj _
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
  exact h.cross k hk l hl

theorem gate (h : Close n δ u A B) (h' : Close n δ u X Y) :
    GateFit n δ u (back A) (back B) X Y := by
  refine ⟨⟨h.pos,h.small,?_,?_,?_⟩,?_⟩
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
      exact h.plus k hk
    exact h'.clear.left i hi
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
      exact h.minus k hk
    exact h'.clear.right i hi
  · intro i hi j hj he
    rcases List.mem_append.mp hi with hi | hi <;>
      rcases List.mem_append.mp hj with hj | hj <;>
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi <;>
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    · exact h.cross k hk l hl
    · contradiction
    · contradiction
    exact h'.cross k hk l hl
  intro i hi
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
  rfl

theorem adjoin (h : Close n δ u A B) (hw : Between n δ w) (he : 16*δ ≤ ε) :
    Close n ε u A (B ++ [w]) := by
  have hh := h.mono (hw.scale_le he)
  refine ⟨h.pos,hh.small,hh.plus,?_,?_⟩
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact hh.minus i hi
    rw [List.mem_singleton.mp hi]
    exact hw.inside he
  intro i hi j hj
  rcases List.mem_append.mp hj with hj | hj
  · exact h.cross i hi j hj
  rw [List.mem_singleton.mp hj]
  exact (div_le_div_of_nonneg_right h.small (by norm_num : (0:ℝ) ≤ 4)).trans
    (hw.dist_inner (h.plus i hi))

theorem marked (h : Close n δ u A B) (hw : Between n δ w) (he : 16*δ ≤ ε) :
    GateFit n ε u [(false,w)] [] A (B ++ [w]) := by
  have hs : Close n ε u [w] [] :=
    ⟨h.pos,h.small.trans (hw.scale_le he),by simpa using hw.inside he,by simp,by simp⟩
  exact hs.gate (h.adjoin hw he)

theorem excess (h : Close n δ u A B) (hw : Between n δ w) (he : 16*δ ≤ ε) :
    GateFit n ε u (back A ++ [(false,w)]) (back B) [] [w] := by
  have hs : Close n ε u [] [w] :=
    ⟨h.pos,h.small.trans (hw.scale_le he),by simp,by simpa using hw.inside he,by simp⟩
  simpa only [back, List.map_append, List.map_cons, List.map_nil] using
    (h.rev.adjoin hw he).rev.gate hs

end Close

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
