module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Pair
import Mathlib.Tactic.FinCases

/-! Fixed masks are admissible even when the background is only
measurable at an exceptional point of its chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open Decay (Shape Mask Hollow perforate)
open Mixed (Symbol Table)
open Stress.Fixed Critical

def Whole (f : Point 2 → ℝ) := ∃ M > (0:ℝ), Hollow 1 M (Fin.elim0 : Config 2 0) f

def Valid {m : ℕ} (z : Config 2 m) (f : Point 2 → ℝ) : Prop := ∃ δ M, Hollow δ M z f

def Cap (a : Mask) : Prop := ∃ r, Shape r a

variable {m : ℕ} {f : Point 2 → ℝ} {x y : Point 2} {a b : Mask}

theorem Whole.empty (h : Whole f) : Valid (Fin.elim0 : Config 2 0) f :=
  ⟨_,_,h.choose_spec.2⟩

theorem Whole.single (h : Whole f) (x : Point 2) (ha : Cap a) :
    Valid ![x] (perforate ![x] ![a] f) := by
  obtain ⟨r,hr⟩ := ha
  have hd : min 1 (r/2) ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos (half_pos hr.pos),min_le_left ..⟩
  exact ⟨_,_,Decay.hollow h.choose_spec.2 (b := ![r])
    (by intro i; fin_cases i; exact hr) hd (fun _ _ h => (h (Subsingleton.elim ..)).elim)
    (by intro i; fin_cases i; exact min_le_right ..)⟩

theorem Whole.double (h : Whole f) (hxy : x ≠ y) (ha : Cap a) (hb : Cap b) :
    Valid ![x,y] (perforate ![x,y] ![a,b] f) := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨s,hs⟩ := hb
  let δ := min 1 (min (dist x y) (min (r/2) (s/2)))
  have hd : δ ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos (lt_min (dist_pos.mpr hxy)
    (lt_min (half_pos hr.pos) (half_pos hs.pos))),min_le_left ..⟩
  have he : δ ≤ dist x y := (min_le_right ..).trans (min_le_left ..)
  have hf : δ ≤ min (r/2) (s/2) := (min_le_right ..).trans (min_le_right ..)
  refine ⟨_,_,Decay.hollow h.choose_spec.2 (b := ![r,s])
    (by intro i; fin_cases i; exact hr; exact hs) hd ?_ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [dist_comm y x,he] at hij ⊢
  intro i
  fin_cases i
  · exact hf.trans (min_le_left ..)
  exact hf.trans (min_le_right ..)

structure Related (g : Point 2 → Point 2) (k : Point 2 → ℝ) (x : Point 2) (a b : Mask) : Prop where
  left : Cap a
  right : Cap b
  aligned : ∀ z, 0 < k z → b (g z - g x) = a (z-x)

structure Conformal {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {t : ℕ → ℝ} {X : ℕ → Observable} (A : Table u ν t X)
    (d : ℝ) (g : Point 2 → Point 2) (k f j : Point 2 → ℝ) : Prop where
  acts : Cloud.Paired A d g k
  chart : Cloud.Chart g k
  left : Whole f
  right : Whole j
  source : ∀ z, 0 < k z → j (g z) = k z ^ (-d) * f z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics
end
