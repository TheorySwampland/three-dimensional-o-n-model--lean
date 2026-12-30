module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Probe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sensors and rules which respect the cube group and the colors. Means
over the letters then move together with the spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory ProbabilityTheory Reference
open Critical Stress.Fixed Meet
open Recovery.Layer.Band.Tree (one combine child extent power merge group)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 Space site site_box site_add digit)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {B : Type} [Fintype B] {m M ℓ : ℕ} (β : Group3 →* Equiv.Perm B)

/-- The action on tables of letters. -/
def carry (a : Group3) (w : Site → B) (i : Site) : B := β a (w (site a.1⁻¹ i))

/-- The action on words of a box. -/
def carryWord (a : Group3) (M : ℕ) : Word B M ≃ Word B M := Equiv.arrowCongr (digit a.1 M) (β a)

/-- The probabilities of the letters move with the spins. -/
def Covariant (U : Sensor Ω B) : Prop :=
  ∀ a σ i b, (U.read (turn a σ) (site a.1 i)).mass (β a b) = (U.read σ i).mass b

/-- The rule respects the action. -/
def Natural (T : Site → Word B M → Law B) : Prop :=
  ∀ a i y b, (T (site a.1 i) (carryWord β a M y)).mass (β a b) = (T i y).mass b

theorem site_inverse (u : Space) (i : Site) : site u (site u⁻¹ i) = i := by
  rw [map_inv]
  exact (site u).apply_symm_apply i

theorem site_inverse' (u : Space) (i : Site) : site u⁻¹ (site u i) = i := by
  rw [map_inv]
  exact (site u).symm_apply_apply i

theorem site_smul' (u : Space) (t : ℕ) (x : Site) : site u (t • x) = t • site u x := by
  rw [site_signed]
  funext i
  simp only [QFTInfra.Lattice.MaximalCorrelation.signedPermutation,Pi.smul_apply,nsmul_eq_mul]
  ring

theorem child_site (u : Space) (i : Site) (d : ↥(box M)) :
    child M (site u i) (digit u M d) = site u (child M i d) := by
  change width M • site u i+site u d.val = site u (width M • i+d.val)
  rw [site_add,site_smul']

omit [Fintype B] in
theorem block_carry (a : Group3) (i : Site) (w : Site → B) :
    block M (site a.1 i) (carry β a w) = carryWord β a M (block M i w) := by
  funext e
  change β a (w (site a.1⁻¹ (child M (site a.1 i) e))) =
    β a (w (child M i ((digit a.1 M).symm e)))
  have h := child_site (M := M) a.1 i ((digit a.1 M).symm e)
  rw [Equiv.apply_symm_apply] at h
  rw [h,site_inverse']

variable {β}

theorem natural_merge {T₀ : Site → Word B M → Law B} {T : Site → Word B m → Law B}
    (h₀ : Natural β T₀) (h : Natural β T) : Natural β (merge T₀ T) := by
  intro a i y b
  change (((Law.array fun d => T₀ (child m (site a.1 i) d) (group B m M (carryWord β a (combine m M) y) d)).bind
    (T (site a.1 i))).mass (β a b)) = (((Law.array fun d => T₀ (child m i d) (group B m M y d)).bind
      (T i)).mass b)
  rw [Law.bind_mass,Law.bind_mass]
  have hg (d : ↥(box m)) : group B m M (carryWord β a (combine m M) y) (digit a.1 m d) =
      carryWord β a M (group B m M y d) := by
    funext e
    change β a (y ((digit a.1 (combine m M)).symm (Recovery.Layer.Band.Tree.grid m M (digit a.1 m d,e)))) =
      β a (y (Recovery.Layer.Band.Tree.grid m M (d,(digit a.1 M).symm e)))
    refine congrArg (fun x => β a (y x)) ((digit a.1 (combine m M)).injective ?_)
    rw [Equiv.apply_symm_apply]
    refine Subtype.ext ?_
    have hc := child_site (M := M) a.1 d.val ((digit a.1 M).symm e)
    rw [Equiv.apply_symm_apply] at hc
    exact hc
  refine Eq.symm (Fintype.sum_equiv (carryWord β a m) _ _ fun x => ?_)
  refine congrArg₂ (·*·) ?_ (h a i x b).symm
  change ∏ d, (T₀ (child m i d) (group B m M y d)).mass (x d) =
    ∏ d, (T₀ (child m (site a.1 i) d) (group B m M (carryWord β a (combine m M) y) d)).mass
      (carryWord β a m x d)
  refine Eq.trans (prod_congr rfl fun d _ => ?_) (Equiv.prod_comp (digit a.1 m) fun d =>
    (T₀ (child m (site a.1 i) d) (group B m M (carryWord β a (combine m M) y) d)).mass
      (carryWord β a m x d))
  rw [hg,child_site]
  have hx : carryWord β a m x (digit a.1 m d) = β a (x d) := by
    change β a (x ((digit a.1 m).symm (digit a.1 m d))) = _
    rw [Equiv.symm_apply_apply]
  rw [hx]
  exact (h₀ a _ _ _).symm

theorem natural_power {T : Site → Word B m → Law B} (h : Natural β T) (k : ℕ) :
    Natural β (power T k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact natural_merge ih h

variable [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]

/-- Letter means move with the spins. -/
theorem given_carry {U : Sensor Ω B} (hU : Covariant β U) (a : Group3) (σ : Ω) {V : Finset Site}
    {f : (Site → B) → ℝ} (hf : DependsOn f (V : Set Site)) :
    ∫ w, f w ∂U.given (turn a σ) = ∫ w, f (carry β a w) ∂U.given σ := by
  obtain ⟨g,hg⟩ := read_word hf
  let c (i : ↥V) : Site := site a.1⁻¹ i.val
  have hc : Function.Injective c := fun x y h => Subtype.ext ((site a.1⁻¹).injective h)
  have h₁ := pick_mean U (turn a σ) (c := fun i : ↥V => i.val) Subtype.val_injective g
    (u := Pi.instFintype)
  have h₂ := pick_mean U σ hc (fun y => g fun i => β a (y i)) (u := Pi.instFintype)
  have h₃ : ∫ w, f w ∂U.given (turn a σ) =
      ∫ w, g (w ∘ fun i : ↥V => i.val) ∂U.given (turn a σ) :=
    integral_congr_ae (.of_forall fun w => hg w)
  have h₄ : ∫ w, f (carry β a w) ∂U.given σ = ∫ w, g (fun i => β a ((w ∘ c) i)) ∂U.given σ :=
    integral_congr_ae (.of_forall fun w => hg _)
  rw [h₃,h₄,h₁]
  refine Eq.trans ?_ h₂.symm
  refine Eq.symm (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl ↥V) (β a)) _ _ fun y => ?_)
  refine congrArg₂ (·*·) (prod_congr rfl fun i _ => ?_) rfl
  have h := hU a σ (c i) (y i)
  rw [show site a.1 (c i) = i.val from site_inverse _ _] at h
  exact h.symm

/-- The output of a natural rule is covariant. -/
theorem covariant_output {P : Recovery.Letter.Sensor B 0 ℓ} (hP : Covariant β (reader P))
    {T : Site → Word B M → Law B} (hT : Natural β T) : Covariant β (reader (one P M T).output) := by
  intro a σ i b
  have hd (j : Site) (c : B) : DependsOn (fun w => (T j (block M j w)).mass c)
      (((univ : Finset ↥(box M)).image (child M j) : Finset Site) : Set Site) := fun w w' h =>
    congrArg (fun y => (T j y).mass c) (funext fun e =>
      h _ (Finset.mem_coe.mpr (mem_image_of_mem _ (mem_univ e))))
  refine (block_mean P T (turn a σ) (site a.1 i) (β a b)).trans ?_
  rw [given_carry hP a σ (hd _ _)]
  refine Eq.trans ?_ (block_mean P T σ i b).symm
  refine integral_congr_ae (.of_forall fun w => ?_)
  change (T (site a.1 i) (block M (site a.1 i) (carry β a w))).mass (β a b) = _
  rw [block_carry,hT a i]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
