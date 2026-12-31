module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Tracks
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Series

/-! Restrict to one fixed arc through all cut operations. For each
summand only those ordinary words actually used in that summand need a
stationary interpretation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

section

open Finset Filter WordJet PowerSeries
open scoped Topology

variable {σ α : Type*} {l : Filter σ} {k : ℕ}
    {p q : σ → Direction} {P Q : PowerSeries ℂ}
    {s : Finset α} {f : α → σ → Direction} {F : α → PowerSeries ℂ}

namespace Tracks

variable {I : Type} [Fintype I] [DecidableEq I]
    {A : σ → Matrix I I Direction} {B V : Matrix I I (PowerSeries ℂ)}

theorem determinant (h : ∀ i j, Tracks l k (fun s => A s i j) (B i j)) :
    Tracks l k (fun s => (A s).det) B.det := by
  simp only [Matrix.det_apply']
  refine Tracks.sum fun τ _ => ?_
  have hc : Tracks l k (fun _ => ((Equiv.Perm.sign τ : ℤ) : Direction))
      ((Equiv.Perm.sign τ : ℤ) : PowerSeries ℂ) := by
    simpa only [map_intCast,Complex.ofReal_intCast] using
      (fixed (l := l) (k := k) ((Equiv.Perm.sign τ : ℤ) : ℝ))
  exact hc.mul (Tracks.prod fun i _ => h _ i)

theorem adjugate (h : ∀ i j, Tracks l k (fun s => A s i j) (B i j)) (i j : I) :
    Tracks l k (fun s => (A s).adjugate i j) (B.adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  refine determinant (A := fun s => (A s).updateRow j (Pi.single i 1)) fun u v => ?_
  by_cases hu : u = j
  · subst u
    by_cases hv : v = i
    · simp only [Matrix.updateRow_self,hv,Pi.single_eq_same]
      exact one
    simp only [Matrix.updateRow_self,Pi.single_eq_of_ne hv]
    exact zero
  simp only [Matrix.updateRow_ne hu]
  exact h u v

def Right (k : ℕ) (B V : Matrix I I (PowerSeries ℂ)) : Prop :=
  ∀ i j, ∀ n ≤ k, coeff n ((B * V) i j) = coeff n ((1 : Matrix I I (PowerSeries ℂ)) i j)

theorem Right.regular (h : Right k B V) : constantCoeff B.det ≠ 0 := by
  have he : B.map constantCoeff * V.map constantCoeff = 1 := by
    rw [← Matrix.map_mul]
    ext i j
    rw [Matrix.map_apply,← coeff_zero_eq_constantCoeff_apply,h i j 0 (Nat.zero_le _),
      coeff_zero_eq_constantCoeff_apply,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_one] at hd
  rw [RingHom.map_det,RingHom.mapMatrix_apply]
  intro hz
  rw [hz,zero_mul] at hd
  exact zero_ne_one hd

theorem Right.identify (h : Right k B V) (i j : I) (n : ℕ) (hn : n ≤ k) :
    coeff n ((B.det)⁻¹ * B.adjugate i j) = coeff n (V i j) := by
  let W := (B.det)⁻¹ • B.adjugate
  have hW : W * B = 1 := by
    rw [show W = (B.det)⁻¹ • B.adjugate from rfl,smul_mul_assoc,Matrix.adjugate_mul,
      smul_smul,PowerSeries.inv_mul_cancel _ h.regular,one_smul]
  have he : coeff n ((W * (1 : Matrix I I (PowerSeries ℂ))) i j) =
      coeff n ((W * (B*V)) i j) := by
    rw [Matrix.mul_apply,Matrix.mul_apply,map_sum,map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [coeff_mul,coeff_mul]
    refine sum_congr rfl fun x hx => ?_
    have := mem_antidiagonal.mp hx
    rw [h t j _ (by omega : x.2 ≤ k)]
  rw [mul_one,← mul_assoc,hW,one_mul] at he
  exact he

theorem inverse (h : ∀ i j, Tracks l k (fun s => A s i j) (B i j))
    (hV : Right k B V) (i j : I) :
    Tracks l k (fun s => Arm.inverse (A s) i j) (V i j) := by
  intro n hn
  rw [← hV.identify i j n hn]
  exact (((determinant h).inv hV.regular).mul (adjugate h i j)) n hn

end Tracks

end

open Finset Filter WordJet PowerSeries Arm
open scoped Topology
variable {σ : Type*} {X α β I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {l : Filter σ} {k : ℕ}
    {v : FormalMultilinearSeries ℝ ℝ X}
    {p q : σ → X → Direction} {P Q : PowerSeries ℂ}
    {s : Finset α} {f : α → σ → X → Direction} {F : α → PowerSeries ℂ}

structure Follows (l : Filter σ) (v : FormalMultilinearSeries ℝ ℝ X) (k : ℕ)
    (p : σ → X → Direction) (P : PowerSeries ℂ) : Prop where
  graded : ∀ s, Graded (p s)
  limit : Tracks l k (fun s => path v (p s)) P

namespace Follows

variable (hv : v 0 = 0)
include hv

theorem constant {u : σ → ℝ} {a : ℝ} (h : Tendsto u l (𝓝 a)) :
    Follows l v k (fun s _ => C (u s)) (C (a:ℂ)) := by
  refine ⟨fun _ => Graded.constant _,?_⟩
  simp only [path_constant hv]
  exact Tracks.constant h

theorem fixed (a : ℝ) : Follows l v k (fun _ _ => C a) (C (a:ℂ)) :=
  constant hv tendsto_const_nhds

theorem mul (h : Follows l v k p P) (g : Follows l v k q Q) :
    Follows l v k (fun s x => p s x * q s x) (P * Q) := by
  refine ⟨fun s => (h.graded s).mul (g.graded s),?_⟩
  have he (s) := path_mul hv (h.graded s) (g.graded s)
  simp only [he]
  exact h.limit.mul g.limit

theorem sum (h : ∀ i ∈ s, Follows l v k (f i) (F i)) :
    Follows l v k (fun t x => ∑ i ∈ s, f i t x) (∑ i ∈ s, F i) := by
  have hg (t) := fun i hi => (h i hi).graded t
  refine ⟨fun t => Graded.sum (hg t),?_⟩
  have he (t) := path_sum hv (hg t)
  simp only [he]
  exact Tracks.sum fun i hi => (h i hi).limit

theorem prod (h : ∀ i ∈ s, Follows l v k (f i) (F i)) :
    Follows l v k (fun t x => ∏ i ∈ s, f i t x) (∏ i ∈ s, F i) := by
  have hg (t) := fun i hi => (h i hi).graded t
  refine ⟨fun t => Graded.prod (hg t),?_⟩
  have he (t) := path_prod hv (hg t)
  simp only [he]
  exact Tracks.prod fun i hi => (h i hi).limit

theorem inverse [Fintype I] [DecidableEq I]
    {A : σ → X → Matrix I I Direction} {B V : Matrix I I (PowerSeries ℂ)}
    (h : ∀ i j, Follows l v k (fun s x => A s x i j) (B i j))
    (hV : Tracks.Right k B V) (i j : I) :
    Follows l v k (fun s x => Arm.inverse (A s x) i j) (V i j) := by
  have hg (s) := fun i j => (h i j).graded s
  refine ⟨fun s => Graded.inverse (A := A s) (hg s) i j,?_⟩
  have he (s) := path_inverse (A := A s) hv (hg s) i j
  simp only [he]
  exact Tracks.inverse (A := fun s => matrix v (A s)) (fun i j => (h i j).limit) hV i j

def embed : ℝ →+* PowerSeries ℂ := PowerSeries.C.comp (algebraMap ℝ ℂ)

theorem mean {g : σ → Multiset α → X → Direction} {G : Multiset α → PowerSeries ℂ}
    (D : Cut.Program α β) (h : ∀ i, Follows l v k (fun s => g s (D.free i)) (G (D.free i))) :
    Follows l v k (fun s x => D.mean C (fun w => g s w x)) (D.mean embed G) :=
  sum hv fun i _ => mul hv (fixed hv (D.weight i)) (h i)

theorem finish {g : σ → X → Cut.Slot α β → Direction} {G : Cut.Slot α β → PowerSeries ℂ}
    (D : Cut.Program α β) (h : ∀ i, ∀ u ∈ D.factors i,
      Follows l v k (fun s x => g s x u) (G u)) :
    Follows l v k (fun s x => D.finish C (g s x)) (D.finish embed G) := by
  have he {K : Type} [CommRing K] (c : ℝ →+* K) (a : Cut.Slot α β → K) :
      D.finish c a = ∑ i, c (D.weight i) * ∏ j, a (D.item i j) := by
    unfold Cut.Program.finish
    refine sum_congr rfl fun i _ => ?_
    rw [D.product i a,Cut.Program.factors,Multiset.map_cons,Multiset.prod_cons,mul_assoc]
  simp only [he]
  exact sum hv fun i _ => mul hv (fixed hv (D.weight i))
    (prod hv fun j _ => h i _ (D.item_mem i j))

end Follows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
