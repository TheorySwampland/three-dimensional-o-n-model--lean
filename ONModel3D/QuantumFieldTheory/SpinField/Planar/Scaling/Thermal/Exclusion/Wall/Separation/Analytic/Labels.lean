module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Price

/-! Read a marked list in its original order. Distinctness makes
the list indices a genuine enumeration of the physical stress sites.
This lets the angular table keep the same two leading letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel

open Filter QFTInfra.Foundation
open scoped Topology
open Delete.Exterior.Packing renaming sites → insertionSites
open Stress.Fixed renaming Observable → Probe

variable {s : Marks} {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {o v : Point 2} {r t A B C : ℝ} {p d : ℕ} {X Y W : ι → Probe}

def label (s : Marks) (k : Fin s.length) : ↥(insertionSites s) :=
  ⟨(s.get k).1, by
    simp only [insertionSites,List.mem_toFinset]
    exact List.mem_map_of_mem (List.get_mem s k)⟩

theorem label_bijective (h : Distinct s) : Function.Bijective (label s) := by
  constructor
  · intro i j he
    have hi := congrArg Subtype.val he
    have hi' := List.Nodup.injective_get (show (s.map Prod.fst).Nodup from h)
    have hj : (⟨i.val,by simp⟩ : Fin (s.map Prod.fst).length) =
        (⟨j.val,by simp⟩ : Fin (s.map Prod.fst).length) := by
      apply hi'
      simpa [label] using hi
    exact Fin.ext (congrArg (@Fin.val (s.map Prod.fst).length) hj)
  rintro ⟨y,hy⟩
  simp only [insertionSites,List.mem_toFinset,List.mem_map] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp hz
  refine ⟨k,Subtype.ext ?_⟩
  exact congrArg Prod.fst hk

def order (s : Marks) (h : Distinct s) := Equiv.ofBijective (label s) (label_bijective h)

def probes (s : Marks) (X Y : Probe) (T : Fin 3 → Probe) :=
  join X Y (fun k : Fin s.length => T (s.get k).2)

def positions (s : Marks) (N : ℕ) (a b : Site) (o : Point 2) (r t : ℝ) :=
  join a b (fun k : Fin s.length => grid N (travel o r t (s.get k).1))

theorem sample_ordered {m : ℕ} {x : ι → Fin (m+2) → Site} {T : Fin m → ι → Probe}
    (hn : Tendsto N l atTop) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : |t| ≤ r) (hs : Within shell s) (hv : 100*r ≤ dist o v)
    (hl : ∀ y z, r/2 * dist y z ≤ dist (travel o r t y) (travel o r t z))
    (e : Fin m ≃ ↥(insertionSites s))
    (hw : Away l N W o v r) (hx : ∀ k, Tendsto (fun i => scale (N i) (x i k))
      l (𝓝 (location e o v r t k))) (hX : Widths l N p A X) (hY : Widths l N d B Y)
    (hT : ∀ j, Widths l N 3 C (T j)) :
    ∀ᶠ i in l, Sample (W i) s (C/(r/100)^3) (max (A/(r/100)^p) (B/(r/100)^d))
      (value (W i) (x i) (join (X i) (Y i) (fun j => T j i))) := by
  have he : m = (insertionSites s).card := by simpa using Fintype.card_congr e
  subst m
  exact sample hn hr hr' ht hs hv hl e hw hx hX hY hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel
end
