module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster.Result

/-! Internal rotations kill all one-point functions. The real part of each complex harmonic reads half its normalized pair on the same limiting configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal shift)
open Half (observable observable_map observable_local observable_cont)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t C D K : ℝ}
  {k l r R : ℕ} {q : Fin k → Label} {b : Fin k → Fin 2}
  {x : Fin k → Site} {y : Fin l → Site} {X : Config 2 k} {Y : Config 2 l}
  {a d : Site}

open Pair (Mode profile)
open Cartesian (amplitude lattice)
open scoped ComplexConjugate

def positiveLabel : Mode → Label
  | .magnetic => .plus
  | .double => .doublePlus

theorem labels_of_mode (b : Mode) :
    Pair.labels b = ![positiveLabel b,(positiveLabel b).flip] := by cases b <;> rfl

theorem repeated (q : Label) : total ![q,q] ≠ 0 := by
  cases q <;> norm_num [total,Fin.sum_univ_two,number]

theorem read_two (hν : IsFreeBoundaryState betaChi ν) (R : ℕ)
    (q : Label) (x y : Site) :
    2 * lattice ν R ![q,q] ![0,0] ![x,y] = kernel ν R ![q,q.flip] ![x,y] := by
  have hs := unbalanced hν (repeated q) R ![x,y]
  have hi (p : Fin 2 → Label) : Integrable
      (fun σ => (Word.read ν R p ![x,y] σ).re) ν.toMeasure :=
    (Complex.continuous_re.comp (Word.continuous_read ..)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  conv_rhs => rw [← add_zero (kernel ..),← hs]
  rw [Word.kernel_eq,Word.kernel_eq,← integral_add (hi _) (hi _),lattice,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Cartesian.read_prod,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Cartesian.part,ite_true,Cartesian.amplitude_flip,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem read_one (hν : IsFreeBoundaryState betaChi ν) (R : ℕ)
    (q : Label) (x : Fin 1 → Site) :
    lattice ν R (fun _ => q) (fun _ => 0) x = 0 := by
  have he : total (fun _ : Fin 1 => q) ≠ 0 := by cases q <;> simp [total,number]
  have hu := unbalanced hν he R x
  simpa only [Word.kernel_eq,Cartesian.read_prod,Cartesian.lattice,Fin.prod_univ_one,
    Cartesian.part,ite_true] using hu

variable [f.NeBot]

theorem two_value (h : Limit.Joint ν η f v) (b : Mode) {X Y : Point 2} (hxy : X ≠ Y) :
    let q := positiveLabel b
    2 * Cartesian.limit ν f v ![q,q] ![0,0] ![X,Y] = profile ν f v b (X-Y) := by
  let q := positiveLabel b
  have hi : Function.Injective ![X,Y] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hxy,hxy.symm]
  have ht := Spatial.lift_index h.grows ![X,Y]
  have ha := Cartesian.moving h (u := id) tendsto_id ![q,q] ![0,0] hi ht
  have hh := Pair.subtract h b hxy (x := fun a => Spatial.index (v a) X)
    (y := fun a => Spatial.index (v a) Y) (ht 0) (ht 1)
  refine tendsto_nhds_unique (ha.const_mul 2) (hh.congr fun a => ?_)
  have he : (fun i => Spatial.index (v a) (![X,Y] i)) =
      ![Spatial.index (v a) X, Spatial.index (v a) Y] := by funext i; fin_cases i <;> rfl
  rw [id_eq,he,read_two h.free,← Pair.kernel_eq h.free,labels_of_mode]

theorem zero (h : Limit.Joint ν η f v) (q : Label) (X : Config 2 1) :
    Cartesian.limit ν f v (fun _ => q) (fun _ => 0) X = 0 := by
  have hi : Function.Injective X := fun _ _ _ => Subsingleton.elim _ _
  have ht := Cartesian.moving h (u := id) tendsto_id (fun _ => q) (fun _ => 0) hi
    (Spatial.lift_index h.grows X)
  exact tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
    (.of_forall fun _ => read_one h.free _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster
end
