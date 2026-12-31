module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal.Code

/-! Pass from one fixed terminal experiment to a sequence of changing
experiments, allowing both the number of atoms and the support of the
observed cylinder to vary with depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

section

open Finset Filter PowerSeries WordJet
open Letter.Period.Magnetic.Short.Power (inverseRoot inverseRoot_at normalized)
open scoped Topology Classical

variable {σ : Type*} {A X ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {l : Filter σ} {b : Module.Basis ι ℝ X}
    {p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ}
    {v : FormalMultilinearSeries ℝ ℝ X} {a : Terminal.Arc ι}
    {U : ℤ → Reference.Expansion σ A X}
    {S : Finset Site}

local notation "R" => MvPowerSeries ι ℝ

open UniqueCFT.Rigidity.Arc (complexSeries)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
variable {F : ι → MvPowerSeries ι ℝ} {k : ℕ}

omit [Fintype A] [DecidableEq ι] in
theorem previous (hF : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hstep : ∀ j x, p (j+1) x = MvPowerSeries.subst (Letter.step F) (p j x))
    (j : ℕ) (w : Letter.Pattern A) :
    read F k (p (-(j:ℤ)) w) = read F k (p 0 w) := by
  induction j with
  | zero => rw [Nat.cast_zero,neg_zero]
  | succ j ih =>
    have he := hstep (-((j+1:ℕ):ℤ)) w
    rw [show -((j+1:ℕ):ℤ)+1 = -(j:ℤ) by omega] at he
    rw [he,Letter.read_step hF] at ih
    exact ih

theorem previous_test (h : Selection.Layer.Word.Limits l b U p) (hv : v 0 = 0)
    (ha : IsLocalHom a) (hr : Residue.Fixed.Represents a (Residue.Fixed.chart b v))
    (hF : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hstep : ∀ j x, p (j+1) x = MvPowerSeries.subst (Letter.step F) (p j x))
    (hk : ∀ i, ∀ m ≤ k, coeff m (a (complexSeries ι (F i))) = 0)
    (j : ℕ) (f : (↥S → A) → ℝ) :
    Follows l v k (fun s => test U s (-(j:ℤ)) f) (target a (p 0) f) := by
  refine ⟨fun s => test_graded U s _ f,fun m hm => ?_⟩
  have he : reduce F k (scalar (p (-(j:ℤ))) f) = reduce F k (scalar (p 0) f) := by
    simp only [reduce,AlgHom.comp_apply,scalar,map_sum,map_mul,previous hF hstep]
  have hx := Selection.Linear.same_coeff (reduce_eq ha hk he) hm
  rw [scalar_map,scalar_map] at hx
  rw [← hx]
  exact test_limit h hv ha hr _ f k m hm

namespace Panel

variable (T : Panel A)

def model (a : Terminal.Arc ι) (q : Letter.Pattern A → R) : PowerSeries ℂ :=
  T.result (T.mass q) (target a q) (fun i => arcMap a (T.root q i))

theorem previous_limit (h : Selection.Layer.Word.Limits l b U p) (hv : v 0 = 0)
    (ha : IsLocalHom a) (hr : Residue.Fixed.Represents a (Residue.Fixed.chart b v))
    (hF : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hstep : ∀ j x, p (j+1) x = MvPowerSeries.subst (Letter.step F) (p j x))
    (hk : ∀ i, ∀ m ≤ k, coeff m (a (complexSeries ι (F i))) = 0)
    (j : ℕ) (hu : T.Positive (T.mass (p 0))) :
    Tracks l k (fun s => path v (T.series (test U s (-(j:ℤ))))) (T.model a (p 0)) :=
  (T.finite (g := fun s => test U s (-(j:ℤ))) hv (previous_test h hv ha hr hF hstep hk j)
    hu (fun t => by rw [← scalar_map,arcMap_zero ha]; rfl) (T.branch (p 0) ha hu k)).limit

end Panel

end

open Finset Filter PowerSeries WordJet
open UniqueCFT.Rigidity.Arc (complexSeries)
open scoped Topology Classical

variable {σ : Type*} {A X ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {l : Filter σ} {b : Module.Basis ι ℝ X}
    {p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ}
    {v : FormalMultilinearSeries ℝ ℝ X} {a : Terminal.Arc ι}
    {U : ℤ → Reference.Expansion σ A X}
    {F : ι → MvPowerSeries ι ℝ} {k : ℕ}

theorem double_limit {E : Type*} [MetricSpace E] {x : ℕ → σ → E} {y : ℕ → E} {z : E}
    (hx : ∀ᶠ j in atTop, Tendsto (x j) l (𝓝 (y j))) (hy : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun t : ℕ × σ => x t.1 t.2) (atTop.curry l) (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  rw [eventually_curry_iff]
  filter_upwards [hx,Metric.tendsto_nhds.mp hy _ (half_pos hε)] with j hj hy
  filter_upwards [Metric.tendsto_nhds.mp hj _ (half_pos hε)] with s hs
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hs hy).trans_eq (add_halves ε))

def sample (T : ℕ → List Signal.Mark → Panel A) (U : ℤ → Reference.Expansion σ A X)
    (s : σ) (j : ℕ) (w : List Signal.Mark) : X → Direction :=
  (T j w).series (test U s (-(j:ℤ)))

omit [FiniteDimensional ℝ X] in
theorem sample_graded (T : ℕ → List Signal.Mark → Panel A) (U : ℤ → Reference.Expansion σ A X)
    (s : σ) (j : ℕ) (w : List Signal.Mark) : Arm.Graded (sample T U s j w) :=
  (T j w).graded _ (test_graded U s (-(j:ℤ)))

def Reaches (q : Letter.Pattern A → MvPowerSeries ι ℝ) (a : Terminal.Arc ι) (k : ℕ)
    (T : ℕ → Panel A) (z : PowerSeries ℂ) : Prop :=
  (∀ᶠ j in atTop, (T j).Positive ((T j).mass q)) ∧
  ∀ m ≤ k, Tendsto (fun j => coeff m ((T j).model a q)) atTop (𝓝 (coeff m z))

theorem sample_limit (h : Selection.Layer.Word.Limits l b U p) (hv : v 0 = 0)
    (ha : IsLocalHom a) (hr : Residue.Fixed.Represents a (Residue.Fixed.chart b v))
    (hF : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hstep : ∀ j x, p (j+1) x = MvPowerSeries.subst (Letter.step F) (p j x))
    (hk : ∀ i, ∀ m ≤ k, coeff m (a (complexSeries ι (F i))) = 0)
    {T : ℕ → List Signal.Mark → Panel A} {w : ℕ → List Signal.Mark} {z : PowerSeries ℂ}
    (ht : Reaches (p 0) a k (fun j => T j (w j)) z) :
    Tracks (atTop.curry l) k (fun t : ℕ × σ => path v (sample T U t.2 t.1 (w t.1))) z := by
  intro m hm
  refine double_limit (x := fun j s => Complex.ofReal (coeff m
    (path v (sample T U s j (w j))))) ?_ (ht.2 m hm)
  filter_upwards [ht.1] with j hj
  exact (T j (w j)).previous_limit h hv ha hr hF hstep hk j hj m hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
