module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Physical

/-! A finite moving word has the expected scalar limit whenever coincident centers move together. No regularity across a collision is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse

open Finset Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Short (locations units)
open Filter
open scoped Classical Topology

variable {κ α ι : Type} [Fintype κ] {F : Frame κ}
    {o : F.Tables} {l : Grade.Gain F o} {b : Book κ} {η : Wide}
    {C A Δ : ℝ} (p : Grade.Raw l b η C A Δ)
    {a : Filter α} {n : ℕ}

structure Follows (a : Filter α) (f : α → Leg) (x : Leg) : Prop where
  center : Tendsto (fun t => (f t).1) a (𝓝 x.1)
  unit : Tendsto (fun t => (f t).2.1.val) a (𝓝 x.2.1.val)
  color : ∀ t, (f t).2.2 = x.2.2

theorem Follows.const (x : Leg) : Follows a (fun _ => x) x :=
  ⟨tendsto_const_nhds,tendsto_const_nhds,fun _ => rfl⟩

theorem evaluation (x : Fin n → Leg) :
    p.L (product x) = if Function.Injective (fun i => (x i).1)
      then (∏ i, (x i).2.1.val^p.δ) * p.K n (fun i => (x i).2.2) (fun i => (x i).1)
      else 0 := by
  let w : Network.Flow.Family := ⟨n,fun i => .inl (x i)⟩
  exact Grade.Raw.law_entry (δ := p.δ) p.exchangeable w

set_option maxHeartbeats 700000 in
theorem limit_fin {f : α → Fin n → Leg} {x : Fin n → Leg}
    (h : ∀ i, Follows a (fun t => f t i) (x i))
    (hc : ∀ i j, (x i).1 = (x j).1 → ∀ᶠ t in a, (f t i).1 = (f t j).1) :
    Tendsto (fun t => p.L (product (f t))) a (𝓝 (p.L (product x))) := by
  simp_rw [evaluation]
  by_cases he : Function.Injective (fun i => (x i).1)
  · rw [ite_eq_left he]
    let g := fun t i => (f t i).1
    let c := fun i => (x i).2.2
    have ht : Tendsto g a (𝓝 (fun i => (x i).1)) := tendsto_pi_nhds.mpr fun i => (h i).center
    have hi : ∀ᶠ t in a, Function.Injective (g t) :=
      ht.eventually ((Stress.Fixed.Construction.isOpen_injective_config n).eventually_mem he)
    have hu : Tendsto (fun t => ∏ i, (f t i).2.1.val^p.δ)
        a (𝓝 (∏ i, (x i).2.1.val^p.δ)) :=
      tendsto_finsetProd _ fun i _ => (h i).unit.rpow_const (Or.inl (x i).2.1.property.ne')
    have hm := (p.continuous n c _ he).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,hi⟩)
    refine (hu.mul hm).congr' ?_
    filter_upwards [hi] with t hi'
    rw [ite_eq_left hi',show (fun i => (f t i).2.2) = c from funext fun i => (h i).color t]
    rfl
  rw [ite_eq_right he]
  simp only [Function.Injective,not_forall] at he
  obtain ⟨i,j,hij,hne⟩ := he
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hc i j hij] with t ht
  exact (ite_eq_right (show ¬ Function.Injective (fun i => (f t i).1)
    from fun hm => hne (hm ht))).symm

theorem limit [Fintype ι] {f : α → ι → Leg} {x : ι → Leg}
    (h : ∀ i, Follows a (fun t => f t i) (x i))
    (hc : ∀ i j, (x i).1 = (x j).1 → ∀ᶠ t in a, (f t i).1 = (f t j).1) :
    Tendsto (fun t => p.L (product (f t))) a (𝓝 (p.L (product x))) := by
  let e := (Fintype.equivFin ι).symm
  have he (u : ι → Leg) : product u = product (u ∘ e) :=
    (Equiv.prod_comp e (token ℝ ∘ u)).symm
  simp_rw [he x,show (fun t => p.L (product (f t))) =
    (fun t => p.L (product (f t ∘ e))) from funext fun t => congrArg p.L (he _)]
  exact limit_fin p (fun i => h (e i)) (fun i j => hc (e i) (e j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse
end
