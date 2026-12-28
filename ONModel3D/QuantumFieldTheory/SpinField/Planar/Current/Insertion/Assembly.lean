module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Unfold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Domination

/-! A current kernel and its splitting into one magnetic pair determine the
insertion on all overlapping compact tests. The charge is read on spheres in
the separated kernel, and no lattice twist enters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ} {G : Mixed}

/-- Narrow pairs avoid all spectators at a fixed separated configuration. -/
theorem ends_eventually {n : ℕ} {v p : Point 2} {y : Config 2 n} (hv : radius v = 1)
    (hi : Function.Injective (Fin.cons p y : Config 2 (n + 1))) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Function.Injective (ends h v p y) := by
  obtain ⟨hp, hy⟩ := Fin.cons_injective_iff.mp hi
  have hr (i : Fin n) : 0 < radius (y i - p) :=
    Stress.Geometry.radius_pos (sub_ne_zero.mpr fun he => hp ⟨i, he⟩)
  have hd : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, h < radius (y i - p) :=
    eventually_all.mpr fun i => eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (hr i))
  filter_upwards [self_mem_nhdsWithin, hd] with h hh hd
  exact ends_injective hh hv hy hd

/-- A splitting written with one mixed kernel gives the magnetic form. -/
theorem pairLimit_of_single
    (hm : ∀ n l (x : Config 2 n), Function.Injective x → G n (Current.spin ∘ l) x = K n l x)
    (hs : Multiple.HasSingleSplitting G Δ B) : HasPairLimit K G Δ B := by
  intro n l v p y hv hi
  refine (hs n (Current.spin ∘ l) y p hi v hv).congr' ?_
  filter_upwards [ends_eventually hv hi] with h hh
  have he (i j : Fin 2) : G (n + 2)
      (Fin.cons (Current.spin i) (Fin.cons (Current.spin j) (Current.spin ∘ l)))
      (ends h v p y) = K (n + 2) (word i j l) (ends h v p y) := by
    rw [← hm _ _ _ hh]
    congr 1
    rw [word, Fin.comp_cons, Fin.comp_cons]
  exact congrArg₂ (fun a b => (2 * h) ^ (2 * Δ - 2) / (8 * Real.pi * B) * (a - b))
    (he 0 1) (he 1 0)

/-- The simultaneous splitting contains the case of one pair without position
derivatives. -/
theorem pairLimit_of_multiple (hs : Multiple.HasPointSplitting K Δ B G) :
    HasPairLimit K G Δ B := by
  intro n l v p y hv hi
  apply tendsto_of_seq_tendsto
  intro u hu
  have hp : ∀ᶠ k in atTop, 0 < u k := hu.eventually self_mem_nhdsWithin
  let h : ℕ → Spacing := fun k => if hk : 0 < u k then ⟨u k, hk⟩ else ⟨1, one_pos⟩
  have hh : ∀ᶠ k in atTop, (h k).val = u k := by
    filter_upwards [hp] with k hk
    simp [h, hk]
  have hv₀ : Vanishing h :=
    (hu.mono_right nhdsWithin_le_nhds).congr' (hh.mono fun _ hk => hk.symm)
  let x : Config 2 (1 + n) := Fin.append ![p] y
  have hx : Function.Injective x := by
    obtain ⟨hp, hy⟩ := Fin.cons_injective_iff.mp hi
    refine Fin.append_injective_iff.mpr ⟨Function.injective_of_subsingleton _, hy,
      fun i j he => hp ⟨j, ?_⟩⟩
    rw [Subsingleton.elim i 0] at he
    exact he.symm
  have hlim := (hs 1 n l [] {x} isCompact_singleton
    (by simpa only [Set.mem_singleton_iff, forall_eq] using hx) (fun _ => ![v])
    (fun _ j => by rw [Subsingleton.elim j 0]; exact hv) (fun k => ![h k])
    (fun j => by
      rw [Subsingleton.elim j 0]
      exact Lattice.Contact.vanishing_atBot hv₀)).tendsto_at (Set.mem_singleton x)
  have hl : Tendsto (fun k => pair K Δ B (h k).val v p l y - flow G v l p y) atTop (𝓝 0) := by
    refine hlim.congr fun k => ?_
    change spinPairKernel K Δ B ![v] ![h k] l x - polarizedKernel G ![v] l x = _
    rw [spinPair_single, polarized_single]
  have ha := hl.add_const (flow G v l p y)
  simp only [sub_add_cancel, zero_add] at ha
  exact ha.congr' (hh.mono fun k hk => by rw [hk]; rfl)

/-- The complete continuum insertion on arbitrary compact tests. -/
theorem current_of_splitting (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hk : IsCurrentKernel K Δ C G)
    (hs : HasPairLimit K G Δ B) : IsConformalCurrent μ K Δ C G (single G) where
  kernel := hk
  measures := single_measures hν hS h hs hk.conformal.correlations.smooth
  smooth _ i _ hf := single_smooth hν hS h hs hk.conformal i hf
  agrees := single_represents hν hS h hs hk.conformal.correlations.smooth
  ward := single_ward hν hS h hs hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
