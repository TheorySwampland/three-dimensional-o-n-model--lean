module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Rotate.Error

/-! Reindex a mixed product without requiring the leading observable to be invariant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe

open Filter MeasureTheory Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Peak.Wall (terminal tendsto_terminal)
open Axis.Purity.Insert (Grid Column)
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ}

open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

theorem sub_head {Z : Fin m → Observable} (hZ : ∀ i, IsBoundedObservable (Z i))
    {B C : Observable} (hB : IsBoundedObservable B) (hC : IsBoundedObservable C)
    (x : Fin (m+1) → Site) :
    Transfer.productWord ν (Fin.cons (B-C) Z) x =
      Transfer.productWord ν (Fin.cons B Z) x - Transfer.productWord ν (Fin.cons C Z) x := by
  have hi (W : Observable) (hW : IsBoundedObservable W) :
      Integrable (fun σ => ∏ i, Fin.cons (α := fun _ : Fin (m+1) => Observable) W Z i (moveSpin (x i) σ)) ν.toMeasure := by
    refine (Transfer.group_bounded (X := Fin.cons (α := fun _ : Fin (m+1) => Observable) W Z) ?_ x Finset.univ).integrable ν
    intro a
    cases a using Fin.cases with
    | zero => exact hW
    | succ a => simpa only [Fin.cons_succ] using hZ a
  unfold Transfer.productWord
  rw [← integral_sub (hi B hB) (hi C hC)]
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Pi.sub_apply,sub_mul]

def perm (p : Equiv.Perm (Fin 3)) (x : Site) := x ∘ p

theorem perm_lattice (p : Equiv.Perm (Fin 3)) : lattice p (fun _ => true) = perm p := by
  funext x i
  simp [lattice,perm,QFTInfra.Lattice.MaximalCorrelation.signedPermutation,Stress.direction]

theorem move_permutation (p : Equiv.Perm (Fin 3)) (x : Site) (σ : SpinConfiguration 2) :
    moveSpin x (σ ∘ perm p) = moveSpin (perm p x) σ ∘ perm p := rfl

theorem permuted_head (hν : IsFreeBoundaryState betaChi ν) {A B : Observable} {s : ℝ}
    (hA : IsBoundedObservable A) (h : WallFilter.Scalar A) (hB : IsBoundedObservable B)
    (v : Fin m → Symbol) (p : Equiv.Perm (Fin 3)) (x : Fin (m+1) → Site) :
    Transfer.productWord ν
      (Fin.cons (fun σ => B (σ ∘ perm p)) (fun i => slot ν s A (v i))) (perm p ∘ x) =
    Transfer.productWord ν (Fin.cons B (fun i => slot ν s A (v i))) x := by
  let V : Fin (m+1) → Observable := Fin.cons B (fun i => slot ν s A (v i))
  have hV (i) : IsBoundedObservable (V i) := by
    cases i using Fin.cases with
    | zero => exact hB
    | succ i => simpa only [V,Fin.cons_succ] using slot_bounded (ν := ν) (t := s) hA (v i)
  have he := integral_signedPermutation (Threshold.reflected hν).1.cubic p (fun _ => true)
    (Transfer.group_bounded hV x Finset.univ).1
  refine Eq.trans ?_ he
  refine integral_congr_ae (.of_forall fun σ => Finset.prod_congr rfl fun i _ => ?_)
  change _ = V i (moveSpin (x i) (σ ∘ lattice p (fun _ => true)))
  rw [perm_lattice,move_permutation]
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [V,Fin.cons_succ,Function.comp_apply]
    rw [← perm_lattice]
    exact (slot_cubic h (v i) _ p (fun _ => true)).symm

theorem permuted_tensor (K : Column g) (p : Equiv.Perm (Fin 3)) (i j : Fin 3) (k : ℕ) :
    residual K (p,fun _ => true) i j k =
      (fun σ => tensor K (p i) (p j) k (σ ∘ perm p)) - tensor K i j k := by
  rw [residual,Rotate.read_error]
  have hc : Rotate.coefficient (p,fun _ => true) i j = 1 := by
    simp [Rotate.coefficient,Stress.direction]
  rw [hc,one_smul]
  have he : g.cell (step k) ∘ (cubeMatrix p (fun _ => true)).mulVec =
      perm p ∘ g.cell (step k) := by
    funext x a
    simp [Grid.cell,Collision.cell,perm,cubeMatrix,Matrix.mulVec,dotProduct,ite_mul,
      Stress.direction]
  simp only [Rotate.turn,tensor,Grid.read,Selection.Network.Mobius.Table.sample_push,he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
end

/-! Recover all coordinate directions by permuting the analytic mixed tensor and its insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe

open Filter MeasureTheory Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Peak.Wall (terminal tendsto_terminal)
open Axis.Purity.Insert (Grid Column)
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ}

theorem sampled_permutation (K : Column g) (hx : Scalar u t X)
    (v : Fin m → Symbol) (p : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    ∀ᶠ k in filter u, ∀ x : Fin (m+1) → Site,
      product ν (corrected K (p,fun _ => true) X v i j) k (perm p ∘ x) =
        product ν (list K X v (p i) (p j)) k x - product ν (list K X v i j) k (perm p ∘ x) := by
  filter_upwards [step_limit.eventually hx.bounded,step_limit.eventually hx.symmetry] with k hb hs
  intro x
  have hc : IsBoundedObservable (tensor K i j k) := g.bounded _ _ _
  have hd : IsBoundedObservable (residual K (p,fun _ => true) i j k) := g.bounded _ _ _
  have ha := hd.add hc
  rw [permuted_tensor,sub_add_cancel] at ha
  unfold product corrected list
  rw [permuted_tensor,sub_head (Z := slots ν t X v (step k)) (fun l => slot_bounded hb (v l)) ha hc]
  congr 1
  exact permuted_head hν hb hs (g.bounded _ _ _) v p x

theorem rotate (K : Column g) (hx : Scalar u t X) (v : Fin m → Symbol)
    (z : Config 2 m) (y : Point 2) (hz : Function.Injective (Fin.cons y z))
    (p : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    field K hx v (fun a b => z a (p b)) (y ∘ p) i j = field K hx v z y (p i) (p j) := by
  let w : Config 2 (m+1) := Fin.cons y z
  let w' : Config 2 (m+1) := Fin.cons (y ∘ p) (fun a b => z a (p b))
  let x := fun k => sites t (step k) ∘ w
  have hw : cube p (fun _ => true) ∘ w = w' := by
    funext i a
    cases i using Fin.cases <;> simp [w,w',cube,Stress.direction]
  have hi : Function.Injective w' := hw ▸ (cube_injective p _).comp hz
  have ht : Tendsto (fun k => Stress.position (mesh (terminal (t (step k)))) ∘ x k)
      (filter u) (𝓝 w) := (sites_limit g.tends w).comp step_limit
  have ht' : Tendsto (fun k => Stress.position (mesh (terminal (t (step k)))) ∘ perm p ∘ x k)
      (filter u) (𝓝 w') := by
    rw [← hw]
    refine tendsto_pi_nhds.mpr fun a => ?_
    refine (((cube_continuous p (fun _ => true)).tendsto _).comp
      (tendsto_pi_nhds.mp ht a)).congr fun k => ?_
    rw [← perm_lattice]
    exact (lattice_at p _ _ _).symm
  have h₁ := (reads K hx v (p i) (p j)).moving (x := x) hz ht
  have h₂ := (reads K hx v i j).moving (x := fun k => perm p ∘ x k) hi ht'
  have h₀ := correction K (p,fun _ => true) hx v i j hi (p := fun k => perm p ∘ x k) ht'
  refine (sub_eq_zero.mp (tendsto_nhds_unique (h₁.sub h₂) (h₀.congr' ?_))).symm
  filter_upwards [sampled_permutation K hx v p i j] with k hk using hk (x k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
