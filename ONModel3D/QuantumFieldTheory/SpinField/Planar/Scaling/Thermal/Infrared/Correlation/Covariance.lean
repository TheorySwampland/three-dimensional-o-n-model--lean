module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere.Kernel

/-! The integrated connected kernel is the physical dipole covariance.
All four test functions have their own disjoint supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Critical Filter MeasureTheory
open Critical.Interaction hiding radius
open QFTInfra.Foundation Collision
open FirstZero.Ball (RealWord Separate integrate)
open scoped Topology ComplexConjugate

variable {P : FieldLaw 2} {H A : Dipole} {K : Kernel 2} {M : MomentFamily 2} {Δ : ℝ}
    {n : ℕ} {l : Fin n → Fin 2} {f : Fin n → RealTest}

open QFTInfra.CFT Stress Stress.Geometry
open FirstZero.Ball (reading)


structure Apart (A H : Dipole) : Prop where
  compact : ∀ i, HasCompactSupport ⇑(rows A H i)
  separate : Separate (rows A H)

theorem Apart.left (h : Apart A H) :
    (∀ i, HasCompactSupport ⇑(block A i)) ∧ Separate (block A) := by
  constructor
  · intro i
    simpa only [rows,Fin.append_left] using h.compact (i.castAdd 2)
  intro i j hij
  simpa only [rows,Fin.append_left] using h.separate
    (show i.castAdd 2 ≠ j.castAdd 2 from (Fin.castAdd_injective _ _).ne hij)

theorem Apart.right (h : Apart A H) :
    (∀ i, HasCompactSupport ⇑(block H i)) ∧ Separate (block H) := by
  constructor
  · intro i
    simpa only [rows,Fin.append_right] using h.compact (Fin.natAdd 2 i)
  intro i j hij
  simpa only [rows,Fin.append_right] using h.separate
    (show Fin.natAdd 2 i ≠ Fin.natAdd 2 j from fun he =>
      hij (Fin.ext (Nat.add_left_cancel (show 2+i.val=2+j.val from congrArg Fin.val he))))

def weighted (K : Kernel 2) (Δ : ℝ) (A H : Dipole) (w : Layout) :=
  connected K Δ w.1 w.2 * mass A H w

theorem formula (hp : HasProducts P) (hm : RepresentsMoments (components P) M)
    (hk : RepresentsSeparated M K) (hu : UnitTwoPoint K Δ) (hd : Apart A H) :
    Integrable (weighted K Δ A H) ∧ dipoleCov P H A = ∫ w, weighted K Δ A H w := by
  have ha (i) := kernel_two hm hk hu A i hd.left.1 hd.left.2
  have hh (j) := kernel_two hm hk hu H j hd.right.1 hd.right.2
  have hs (i j) := kernel_four hm hk A H i j hd.compact hd.separate
  let F := fun i j (w : Layout) => four K w.1 w.2 i j * mass A H w
  let B := fun (A : Dipole) (u : Plane) => chord Δ u * density A u
  have hi (i j) : Integrable (F i j) := (hs i j).1
  have hj (i) := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  have hr := (integrable_finsetSum Finset.univ (fun i _ => hj i)).div_const (4:ℝ)
  have hb : Integrable (fun w : Layout => B A w.1 * B H w.2) :=
    (ha 0).1.mul_prod (hh 0).1
  have he : weighted K Δ A H = fun w : Layout =>
      (∑ i, ∑ j, F i j w)/4 - B A w.1 * B H w.2 := by
    funext w
    simp only [weighted,connected,F,← Finset.sum_mul,B,mass]
    ring
  rw [he]
  refine ⟨hr.sub hb,?_⟩
  have hp' : (∫ w : Layout, B A w.1 * B H w.2) = (∫ u, B A u) * ∫ v, B H v :=
    integral_prod_mul (B A) (B H)
  rw [dipole_eq hp,integral_sub hr hb,integral_div,
    integral_finsetSum _ (fun i _ => hj i),hp']
  simp only [integral_finsetSum _ (fun j _ => hi _ j), (hs _ _).2, (ha _).2, (hh _).2]
  simp only [F,B,Fin.sum_univ_two]
  ring

theorem actual {S : LatticeFamily} (hS : IsRawField S) (hP : P ∈ Reheat.family S)
    (ht : Scales P Δ) (hd : Apart A H) :
    Integrable (weighted (Reheat.componentKernel P) Δ A H) ∧
    dipoleCov P H A = ∫ w, weighted (Reheat.componentKernel P) Δ A H w := by
  obtain ⟨_,_,_,h⟩ := hP
  obtain ⟨_,_,hr,hk,_,_,hu⟩ := h.canonical hS ht
  exact formula (hasProducts_limit h.field) hr.1 hk hu hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
