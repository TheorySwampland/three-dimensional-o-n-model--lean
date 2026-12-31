module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover.Screen

/-! The phase schedule selects a finite mask in each tested annulus.
A bound for all mixed disclosures applies with no dependence on the phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter Reference Carrier
open Growth.Private (Frame Guarded)
open Joining.Projection (costAt)
open Passage.Cover (selected)
open History (Stage Disclosure atIndex before_iff grade_eq)
open Balance.Phase (address lift)
open Recovery.Letter (Word)
open scoped Classical

variable {B D U : Type} [Fintype B] [Fintype U] {m r j R L₀ : ℕ}
    {e : Growth.Experiment B m} {b : U → B} {s : List (Stage (Word D r × U))}
    {ι : Type} {l : Filter ι} {E₀ : ι → Growth.Experiment B m}
    {v : ∀ z, Frame (E₀ z) D U r} {d E : ℝ}

def partialRecord (a : Frame e D U r) (u : Stage (Word D r × U)) (S : Finset Site) :
    Ports e.State where
  all z x y := a.cell z x = a.cell z y
  visible z x y := selected u S z (a.cell z x) (a.cell z y)
  kept z x y := selected u S z (a.cell z x) (a.cell z y)

def mask (t : Tile.Residue j R) (x : Site) (n : ℕ) :=
  (Trace.window n x).filter fun z => address j (lift t + z) < address j (lift t + x)

theorem masked (h : Disclosure (b ∘ Prod.snd) s) (a : Frame e D U r)
    (t : Tile.Residue j R) (u : Draw.Task s.length R) {n : ℕ} {z : Site}
    (hz : z ∈ Trace.window n u.2.val) (x y : e.State) :
    selected (atIndex s u.1) (mask t u.2.val n) z (a.cell z x) (a.cell z y) ↔
      a.known b s j t u z x y := by
  rw [selected,before_iff h.order,mask,mem_filter,Frame.known]
  simp only [hz,true_and,History.grade_eq]
  exact and_assoc

def Screen (l : Filter ι) (v : ∀ z, Frame (E₀ z) D U r)
    (s : List (Stage (Word D r × U))) (L₀ : ℕ) (d E : ℝ) : Prop :=
  ∀ a ∈ s, ∀ S i n, 4 ≤ n → L₀ ≤ n →
    ∀ᶠ z in l, Deep (E₀ z).mass (partialRecord (v z) a S) i 0 n (costAt d E n)

def Last (l : Filter ι) (v : ∀ z, Frame (E₀ z) D U r) (b : U → B)
    (L₀ : ℕ) (d E : ℝ) : Prop :=
  ∀ {w n : ℕ}, 3*w ≤ 2*n → 4 ≤ n → L₀ ≤ n →
    ∀ᶠ z in l, Deep (E₀ z).mass ((v z).terminal b) 0 w n (costAt d E n)

theorem guarded (j : ℕ) (h : Disclosure (b ∘ Prod.snd) s) (hl : 4 ≤ L₀)
    (hs : Screen l v s L₀ d E) (ht : Last l v b L₀ d E) : Guarded l v b s j L₀ d E := by
  refine ⟨?_,ht⟩
  intro n R _ hn _ t u _
  have hy := (le_max_right 1 L₀).trans hn
  filter_upwards [hs (atIndex s u.1) (List.get_mem _ _) (mask t u.2.val n) u.2.val n
    (hl.trans hy) hy] with z hz
  intro A Y Z _ f a g htest
  refine hz f a g ⟨htest.center,?_,?_,htest.long⟩
  · intro x y he i hi
    exact (masked h _ t u (mem_sdiff.mp hi).1 x y).mpr (htest.visible x y he i hi)
  intro x y he ha
  exact htest.short x y he fun i hi =>
    (masked h _ t u (mem_sdiff.mp hi).1 x y).mp (ha i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
