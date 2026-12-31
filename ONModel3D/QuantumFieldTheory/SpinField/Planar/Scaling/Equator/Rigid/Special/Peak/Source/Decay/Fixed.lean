module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Mask
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The far cutoff can now be removed with arbitrary masks at
both finite points. The common normalization remains unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point Config)
open scoped Topology
open Mixed (Symbol Table)
open Stress.Fixed
open Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame)
open Source.Insertion (cov)

variable {M r s : ℝ} {F : ℕ → Frame} {p q : ℕ → Site} {x y : Point 2} {a b : Mask}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {X : ℕ → Observable} {g : ℕ → Point 2 → ℝ} {f : Point 2 → ℝ}

def one {t : ℕ → ℝ} (A : Table u ν t X) (f : Point 2 → ℝ)
    (k : Symbol) (x : Point 2) (a : Mask) :=
  normalized A ![k] ![x] f (perforate ![x] ![a] f)

def two {t : ℕ → ℝ} (A : Table u ν t X) (f : Point 2 → ℝ)
    (k l : Symbol) (x y : Point 2) (a b : Mask) :=
  normalized A ![k,l] ![x,y] f (perforate ![x,y] ![a,b] f)

def jointValue {t : ℕ → ℝ} (A : Table u ν t X) (f : Point 2 → ℝ)
    (k l : Symbol) (x y : Point 2) (a b : Mask) :=
  two A f k l x y a b - one A f k x a * one A f l y b

variable (A : Table u ν (time F) X) (h : Setup u F ν X)
    (he : ∀ᶠ i in u, Applied M (g i)) (hg : tracks u g f)

include h he hg

theorem single_limit (k : Symbol) (ha : Shape r a)
    (hp : Tendsto (fun i => (F i).position (p i)) u (𝓝 x)) :
    Tendsto (fun i => (F i).mean (g i) (probe (F i) (X i) k (p i) a (g i)))
      u (𝓝 (one A f k x a)) := by
  let z (i) : Fin 1 → Site := ![p i]
  have hz : Tendsto (centers F z) u (𝓝 (![x] : Config 2 1)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    fin_cases j
    exact hp
  have hd : min 1 (r/2) ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos (half_pos ha.pos),min_le_left ..⟩
  refine (ratio_limit A h he hg ![k] hz (a := ![a]) (b := ![r])
    (by intro i; fin_cases i; exact ha) hd (fun _ _ h => (h (Subsingleton.elim ..)).elim)
    (by intro j; fin_cases j; exact min_le_right ..)).congr' ?_
  filter_upwards [he,h.smooth] with i hi hi'
  exact (probe_one hi' hi.compact.choose_spec.1.compact _ _ _ ha).symm

theorem double_limit (k l : Symbol) (ha : Shape r a) (hb : Shape s b)
    (hp : Tendsto (fun i => (F i).position (p i)) u (𝓝 x))
    (hq : Tendsto (fun i => (F i).position (q i)) u (𝓝 y))
    (hd : 8*r + 8*s < dist x y) :
    Tendsto (fun i => (F i).mean (g i) (probe (F i) (X i) k (p i) a (g i) *
      probe (F i) (X i) l (q i) b (g i))) u (𝓝 (two A f k l x y a b)) := by
  let z (i) : Fin 2 → Site := ![p i,q i]
  have hz : Tendsto (centers F z) u (𝓝 (![x,y] : Config 2 2)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    fin_cases j
    · exact hp
    exact hq
  let δ := min 1 (min (r/2) (s/2))
  have hδ : δ ∈ Ioc (0:ℝ) 1 :=
    ⟨lt_min one_pos (lt_min (half_pos ha.pos) (half_pos hb.pos)),min_le_left ..⟩
  have h₁ : δ ≤ r/2 := (min_le_right ..).trans (min_le_left ..)
  have h₂ : δ ≤ s/2 := (min_le_right ..).trans (min_le_right ..)
  have h₃ : δ < dist x y := by linarith only [ha.pos,hb.pos,h₁,hd]
  have h₄ : Pairwise fun i j => δ < dist (![x,y] i) (![x,y] j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [dist_comm y x,h₃] at hij ⊢
  refine (ratio_limit A h he hg ![k,l] hz (a := ![a,b]) (b := ![r,s])
    (by intro i; fin_cases i; exact ha; exact hb) hδ h₄
    (by intro j; fin_cases j; exact h₁; exact h₂)).congr' ?_
  filter_upwards [he,h.smooth,(hp.dist hq).eventually_const_le hd] with i hi hi' hd'
  exact (probe_two hi' hi.compact.choose_spec.1.compact _ _ _ ha hb hd').symm

theorem joint_limit (k l : Symbol) (ha : Shape r a) (hb : Shape s b)
    (hp : Tendsto (fun i => (F i).position (p i)) u (𝓝 x))
    (hq : Tendsto (fun i => (F i).position (q i)) u (𝓝 y))
    (hd : 8*r + 8*s < dist x y) :
    Tendsto (fun i => cov (F i) (g i) (probe (F i) (X i) k (p i) a (g i))
      (probe (F i) (X i) l (q i) b (g i))) u (𝓝 (jointValue A f k l x y a b)) :=
  (double_limit A h he hg k l ha hb hp hq hd).sub
    ((single_limit A h he hg k ha hp).mul (single_limit A h he hg l hb hq))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
