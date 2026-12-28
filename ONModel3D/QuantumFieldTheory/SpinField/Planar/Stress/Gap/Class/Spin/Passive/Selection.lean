module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Passive.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Passive.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Action

/-!
# Selecting one magnetic charge in a separated triple

Choose a diagonal radius for the required three-point reading at the
same time as the prediction power and all magnetic tests.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.Passive

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tower
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p t : ℝ}
    {n : ℕ → ℕ} {m k : ℕ} {ι : Type} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {κ : Fin 3 × Fin 3 → ι}
    {θ : ι → ι} {i : ι} {V : Point 2 → Point 2} {g : Point 2 → ℝ}
    {A : Point 2 → Tensor} {y : Config 2 m}

variable {q : Point 2} {x : Config 2 2} {d : Fin 2} {b D R : ℝ}
    {F : ℝ → ℕ → Observable} {r : ℝ → ℕ → ℕ}

def measureLeg (ν : ProbabilityMeasure (SpinConfiguration 2)) (Y : ι → PointSource n)
    (l : Fin 2 → ι) (q : Point 2) (x : Config 2 2) (j : ℕ) (U : Observable) :=
  Flux.pairing ν (Stencil.site (mesh (n j)) q) U
    (Flux.spectators Y l j (Stencil.site (mesh (n j)) ∘ x))

theorem measureLeg_eq (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hd : (Y (σ d)).X = (PointSource.spin z n d).X)
    (i : ι) (q : Point 2) (x : Config 2 2) (j : ℕ) (U : PointSource n) :
    PointSource.reading ν ![U,PointSource.spin z n d,Y i] id j
      (Stencil.site (mesh (n j)) ∘ (Fin.cons q x : Config 2 3)) =
      measureLeg ν Y ![σ d,i] q x j (U.X j) := by
  simp only [PointSource.reading,Transfer.productWord,Fin.prod_univ_three,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,id_eq,Function.comp_apply,
    measureLeg,Flux.pairing,Flux.spectators,boxWord,Fin.prod_univ_two,
    QFTInfra.LatticeMaximalCorrelation.shift,hd,mul_assoc]
  rfl

theorem Approximation.represents (h : Approximation ν n p D R F r)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hp : p ≤ Δ+1)
    (hi : Fades ν (magneticTests z) n F)
    (hd : (Y (σ d)).X = (PointSource.spin z n d).X)
    (hx : Function.Injective (Fin.cons q x))
    (hl : ∀ᶠ t in 𝓝[>] (0:ℝ),
      Tendsto (fun j => measureLeg ν Y ![σ d,i] q x j (F t j)) atTop (𝓝 b)) :
    Represents ν z Δ (Y i) b := by
  let P (m j : ℕ) (t : ℝ) := dist (measureLeg ν Y ![σ d,i] q x j (F t j)) b < accuracy m
  obtain ⟨U,m,t,hu,hhidden,hm,_,he⟩ := h.select hν ht hn hi (P := P)
    (fun k => hl.mono fun _ hk => Metric.tendsto_nhds.mp hk _ (accuracy_pos k))
  let w := (Fin.cons q x : Config 2 3)
  let sites := fun j => Stencil.site (mesh (n j)) ∘ w
  refine Represents.single (P := ⟨U,hu.mono hp,hhidden,d,sites,w,hx,
    Compact.representatives (mesh_vanishing.comp hn) w,b,?_⟩)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [he,(accuracy_zero.comp hm).eventually_lt_const hε] with j hj hj'
  unfold sites w
  rw [measureLeg_eq ν hd, hj.1]
  exact lt_trans hj.2 hj'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.Passive
end
