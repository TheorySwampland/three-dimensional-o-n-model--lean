module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A reading of a product of separated local factors is bounded by the
product of their first predictions, each on its own window. The factors
may be magnetic legs, powers of a leg or a centered insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical Stress Finset
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Detect (gibbsAverage freeCube prediction Row)
open NonGaussian (betaChi)
open Dose.Prediction (Clear Apart)
open Insertion (Products walls walls_bounded walls_depends average_translate)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {β : ℝ} {S R : ℕ} {l : Observable → ℝ} {N C : ℝ}

theorem average_mul {Λ : Finset Site} {X K : Observable} (hX : Measurable X) (hK : Measurable K)
    (h : ∀ σ η, K (fillRegion Λ σ η) = K σ) :
    gibbsAverage β Λ (fun σ => X σ * K σ) = fun σ => gibbsAverage β Λ X σ * K σ := by
  funext σ
  rw [Detect.gibbsAverage_finite (show Measurable fun σ => X σ * K σ from hX.mul hK),
    Detect.gibbsAverage_finite hX]
  simp only [← integral_patternLaw,h,integral_mul_const]

theorem Reader.zero (h : Reader β S l) : l 0 = 0 := by
  have := h.smul 0 0 continuous_const
  rwa [zero_smul,zero_mul] at this

theorem Reader.sum (h : Reader β S l) {J : Type*} (s : Finset J) (a : J → ℝ)
    {X : J → Observable} (hX : ∀ j, Continuous (X j)) :
    l (fun σ => ∑ j ∈ s, a j * X j σ) = ∑ j ∈ s, a j * l (X j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact h.zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [show (fun σ => a j * X j σ + ∑ i ∈ s, a i * X i σ) =
      a j • X j + fun σ => ∑ i ∈ s, a i * X i σ from rfl,
      h.add _ _ ((hX j).const_smul _)
        (continuous_finsetSum s fun i _ => (hX i).const_mul (a i)),h.smul _ _ (hX j),ih]

variable {I : Type} [Fintype I] [DecidableEq I] {z : I → Site} {r : I → ℕ} {F : I → Observable}

theorem continuous_move (u : Site) :
    Continuous fun σ : SpinConfiguration 2 => moveSpin u σ :=
  continuous_pi fun x => continuous_apply (u + x)

omit [Fintype I] in
private theorem walls_continuous (hF : ∀ i, Continuous (F i)) (s : Finset I) (i : I) :
    Continuous (walls β r F s i) := by
  unfold walls
  split
  · exact continuous_update _ (hF i)
  exact hF i

private theorem spectator (hz : Clear z r univ) (i : I)
    (hd : ∀ i, DependsOn (F i) (box (r i) : Set Site)) (σ : SpinConfiguration 2)
    (η : Pattern 2 (move (z i) (box (r i - 1)))) :
    (∏ j ∈ univ.erase i, F j (moveSpin (z j) (fillRegion _ σ η))) =
      ∏ j ∈ univ.erase i, F j (moveSpin (z j) σ) := by
  refine prod_congr rfl fun j hj => hd j fun u hu => ?_
  have hu' : u ∈ box (max 1 (r j)) := by
    rwa [max_eq_right (show 1 ≤ r j from (hz j (mem_univ j)).1)]
  have hn := hz.remote (mem_univ i) (ne_of_mem_erase hj).symm hu'
  have hn' : z j + u ∉ move (z i) (box (r i - 1)) := by
    intro h
    apply hn
    exact (mem_move (z i) _).mp (by simpa using h)
  change fillRegion _ σ η (z j + u) = σ (z j + u)
  exact dite_eq_right hn'

theorem Reader.walls (h : Reader β S l) (hz : Clear z r univ)
    (hS : ∀ i, move (z i) (box (r i - 1)) ⊆ box S) (hF : ∀ i, Continuous (F i))
    (hd : ∀ i, DependsOn (F i) (box (r i) : Set Site)) (s : Finset I) :
    l (fun σ => ∏ i, F i (moveSpin (z i) σ)) =
      l (fun σ => ∏ i, Insertion.walls β r F s i (moveSpin (z i) σ)) := by
  have hr (i) : 0 < r i := (hz i (mem_univ i)).1
  induction s using Finset.induction_on with
  | empty => simp [Insertion.walls]
  | @insert i s hi ih =>
    let G := Insertion.walls β r F s
    have hx : G i = F i := ite_eq_right hi
    have hc := walls_continuous (β := β) (r := r) hF s
    have hK : Continuous fun σ => ∏ j ∈ univ.erase i, G j (moveSpin (z j) σ) :=
      continuous_finsetProd _ fun j _ => (hc j).comp (continuous_move _)
    have hX : Continuous fun σ => F i (moveSpin (z i) σ) := (hF i).comp (continuous_move _)
    have he := h.update _ (hS i)
      (fun σ => F i (moveSpin (z i) σ) * ∏ j ∈ univ.erase i, G j (moveSpin (z j) σ)) (hX.mul hK)
    rw [average_mul hX.measurable hK.measurable (spectator hz i (walls_depends hr
      (fun i => .of_continuous (hF i)) hd))] at he
    simp only [average_translate (hF i).measurable] at he
    have hw (σ) : (∏ j ∈ univ.erase i,
          Insertion.walls β r F (insert i s) j (moveSpin (z j) σ)) =
        ∏ j ∈ univ.erase i, G j (moveSpin (z j) σ) :=
      prod_congr rfl fun j hj => by simp [G,Insertion.walls,ne_of_mem_erase hj]
    rw [ih]
    refine (congrArg l (funext fun σ => ?_)).trans (he.symm.trans
      (congrArg l (funext fun σ => ?_)))
    · rw [← mul_prod_erase _ _ (mem_univ i)]
      exact congrArg (· * _) (congrFun hx _)
    rw [← mul_prod_erase _ _ (mem_univ i),hw]
    exact congrArg (· * _) (congrFun
      (ite_eq_left (mem_insert_self i s) : Insertion.walls β r F (insert i s) i = _).symm _)

/-- The window of every factor lies in the box where the reading is bounded. -/
structure Inside (S R : ℕ) (z : I → Site) (r : I → ℕ) : Prop where
  clear : Clear z r univ
  update : ∀ i, move (z i) (box (r i - 1)) ⊆ box S
  window : ∀ i, move (z i) (box (r i)) ⊆ box R
  large : ∀ i, move (z i) (box (4 * r i)) ⊆ box (4 * R)

theorem pieces_bound : ∃ C : ℝ, 1 ≤ C ∧
    ∀ β ∈ Set.Icc 0 betaChi, ∀ (S R : ℕ) (l : Observable → ℝ) (N : ℝ), 0 < R → 0 ≤ N →
      Reader β S l → Bounded β l R N → ∀ (I : Type) [Fintype I] [DecidableEq I]
        (z : I → Site) (r : I → ℕ) (F : I → Observable), Inside S R z r →
        (∀ i, Continuous (F i)) → (∀ i, DependsOn (F i) (box (r i) : Set Site)) →
        |l (fun σ => ∏ i, F i (moveSpin (z i) σ))| ≤
          N * ∏ i, C * prediction β (F i) (r i) := by
  obtain ⟨C,hC,hp,_⟩ := Insertion.interiors Current.bounded_twist
  refine ⟨C,hC,?_⟩
  intro β hβ S R l N hR hN hl hb I _ _ z r F hz hF hd
  have hr (i) : 0 < r i := (hz.clear i (mem_univ i)).1
  let G := Insertion.walls β r F univ
  have hG (i) : G i = gibbsAverage β (box (r i - 1)) (F i) := ite_eq_left (mem_univ i)
  have hc (i) : Continuous (G i) := walls_continuous (β := β) (r := r) hF univ i
  have hGd (i) : DependsOn (G i) (box (r i) : Set Site) :=
    walls_depends hr (fun i => .of_continuous (hF i)) hd i
  let X : Observable := fun σ => ∏ i, G i (moveSpin (z i) σ)
  have hX : Continuous X := continuous_finsetProd _ fun i _ => (hc i).comp (continuous_move _)
  have hXd : DependsOn X (box R : Set Site) := fun σ τ h => prod_congr rfl fun i _ =>
    hGd i fun u hu => h (z i + u) (mem_coe.mpr (hz.window i ((mem_move (z i) u).mpr hu)))
  rw [hl.walls hz.clear hz.update hF hd univ]
  refine (hb X hX hXd).trans (mul_le_mul_of_nonneg_left ?_ hN)
  refine (Detect.prediction_le_integral hR hX.measurable
    ((IsBoundedObservable.of_continuous hX).integrable _)).trans ?_
  have ha : Apart z r := fun i j hij =>
    lt_of_le_of_lt (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
      ((hz.clear i (mem_univ i)).2 j hij)
  have hh := hp β hβ R z r hr ha hz.large G (fun i => .of_continuous (hc i)) hGd
  simp only [X,abs_prod]
  refine hh.trans_eq (prod_congr rfl fun i _ => ?_)
  rw [hG]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
end
