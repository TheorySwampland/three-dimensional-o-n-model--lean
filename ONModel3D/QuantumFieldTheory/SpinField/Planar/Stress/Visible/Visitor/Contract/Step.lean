module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Contract.Anchor

/-!
# Integrating the one-shell Ward identity

Each magnetic prefix has positive width. The exterior test is
differentiated before the outermost width contracts.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Sphere (Reading planePair planeMirror planeNorm)
open Insertion (pair pair_symm)
open Shell.Visitor (labels points)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ}
    {V : Local c n} {Δ p B ρ ε : ℝ}
    {m : ℕ} {y : Config 2 m} {x : Point 2} {F : Reading}

variable {k d : ℕ} {r t : ℝ} {X : Config 2 k} {w : Fin k → ℝ}

variable {T : Moving}

theorem Displays.flux_eventually {bs : List (Point 2)} {w : Fin bs.length → ℝ}
    {P : Stack bs.length r} (hP : Displays P F (normalized G c Δ B bs ρ w))
    (l : Fin m → Fin 2) (hy : Beyond r y) :
    flux (split G c Δ B) bs ρ w m l =ᶠ[𝓝 y]
      fun z => ∫ u in shell bs.length, P.eval F u m l z := by
  rw [flux_eq]
  filter_upwards [hy.neighborhood] with z hz
  exact setIntegral_congr_fun (compact_shell _).measurableSet fun u hu => hP u hu l hz

theorem Regular.shell_integrable (hT : Regular T) (q : Fin k → Fin 2)
    (l : Fin m → Fin 2) (hx : Cluster (r/4) X) (hy : Beyond r y) (b : Point 2) (hr : 0 < r) :
    IntegrableOn (fun x => T (k+m) (strain (field b) x) (Fin.append q l)
      (r • x) (Fin.append X y)) unitShell := by
  have hc : Continuous (strain (field b)) :=
    continuous_matrix (strain_isWindow (field_compact _)).continuous_entry
  apply ContinuousOn.integrableOn_compact compact_unitShell
  intro x h
  exact hT.tendsto (Fin.append q l) hc.continuousWithinAt
    (continuousWithinAt_id.const_smul r) tendsto_const_nhds
    (Eventually.of_forall fun _ => strain_symm _ _) (strain_symm _ _)
    (hx.apart (unit_moving hr h) hy hr)

theorem Stack.one (P : Stack k (r/4)) (h : Law punctured Δ F T)
    (hT : Regular T) (hfar : Global.Vanishes T)
    (hf : ∀ {m : ℕ} (l : Fin m → Fin 2) (y : Config 2 m),
      Function.Injective (withCenter y) → AnalyticAt ℝ (F m l) y)
    (b : Point 2) (hr : 0 < r) (l : Fin m → Fin 2) (hy : Beyond r y)
    {v : Config 2 k} (hv : v ∈ shell k) :
    differential Δ b (P.eval F v m l) y =
      -(∫ x in unitShell, P.anchored T b (Fin.cons x v) m l y) := by
  have he : (∫ x in unitShell, P.anchored T b (Fin.cons x v) m l y) =
      ∫ x in unitShell, P.insert T b (Fin.cons x v) m l y :=
    setIntegral_congr_fun compact_unitShell.measurableSet fun _ hx =>
      P.regular_eq hT b hr (shell_cons.mpr ⟨hx,hv⟩) l hy
  rw [he]
  simp only [Stack.insert, Fin.cons_zero, Fin.tail_cons]
  have hi (j : P.ι) (_ : j ∈ Finset.univ) : IntegrableOn (fun x => P.factor j v *
      (r^4 * T (P.length+m) (strain (field b) x) (Fin.append (P.label j) l)
        (r • x) (Fin.append (P.point j v) y))) unitShell :=
    ((hT.shell_integrable _ l (P.cluster j v hv) hy b hr).const_mul _).const_mul _
  let H (j : P.ι) (z : Config 2 m) :=
    F (P.length+m) (Fin.append (P.label j) l) (Fin.append (P.point j v) z)
  have hd (j : P.ι) : DifferentiableAt ℝ (H j) y :=
    ((hf _ _ ((P.cluster j v hv).join (hy.descend hr))).comp
      (f := fun z => Fin.append (P.point j v) z) (Compact.Active.append_analytic _ y)).differentiableAt
  refine (differential_sum hd (fun j => P.factor j v) Δ b).trans ?_
  rw [integral_finsetSum _ hi, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [H]
  rw [h.prefix_flux hT hfar hf _ _ (P.cluster j v hv) hy b hr,
    integral_const_mul, integral_const_mul, mul_neg]

theorem Stack.boundary (P : Stack k (r/4)) (h : Law punctured Δ F T)
    (hT : Regular T) (hfar : Global.Vanishes T)
    (hf : ∀ {m : ℕ} (l : Fin m → Fin 2) (y : Config 2 m),
      Function.Injective (withCenter y) → AnalyticAt ℝ (F m l) y)
    (b : Point 2) (hr : 0 < r) (l : Fin m → Fin 2) (hy : Beyond r y) :
    differential Δ b (fun z => ∫ u in shell k, P.eval F u m l z) y =
      -(∫ u in shell (k+1), P.anchored T b u m l y) := by
  rw [(P.eval_joint l hf).int_differential (hy.descend hr),
    shell_integral ((P.anchored_joint hT b hr l).integrable hy),← integral_neg]
  exact setIntegral_congr_fun (compact_shell _).measurableSet
    fun _ hu => P.one h hT hfar hf b hr l hy hu

theorem Stack.action_eq (P : Stack k (r/4)) (hn : Tendsto n atTop atTop) (hG : V.Profile ν z G)
    (Δ B : ℝ) (b : Point 2) (ht : t ∈ Set.Ioo 0 (r/100))
    {u : Config 2 (k+1)} (hu : u ∈ shell (k+1)) (l : Fin m → Fin 2)
    (hy : Beyond r y) (ds : List (Point 2)) :
    actions Δ ds ((P.extend Δ B b ht).eval (reading G c) u m l) y =
      actions Δ ds (P.anchored (positive G c Δ B t) b u m l) y := by
  apply actions_congr
  filter_upwards [hy.neighborhood] with x hx
  exact (P.eval_insert hn hG Δ B b ht hu l hx).trans (P.positive_eq G c Δ B t b u l x).symm

theorem Displays.action_limit {bs : List (Point 2)} {w : Fin bs.length → ℝ}
    {P : Stack bs.length (r/4)}
    (hP : Displays P (reading G c) (normalized G c Δ B bs (ρ/4) w))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : V.Degree p) (hG : V.Profile ν z G)
    (hr : 0 < r) (hρ : ρ/64 = r) (b : Point 2) (ds : List (Point 2))
    (l : Fin m → Fin 2) (hy : Beyond r y) :
    Tendsto (fun t => actions Δ ds
      (flux (split G c Δ B) (b::bs) ρ (Fin.cons t w) m l) y) (𝓝[>] (0:ℝ))
      (𝓝 (actions Δ ds (fun z => ∫ u in shell (bs.length+1),
        P.anchored (mixed G c Δ B) b u m l z) y)) := by
  have hT := Compact.active_regular hν hS h ht hn hd hG B
  have hf : ∀ {m : ℕ} (l : Fin m → Fin 2) (y : Config 2 m),
      Function.Injective (withCenter y) → AnalyticAt ℝ (reading G c m l) y :=
    fun _ _ hy => hG.analytic_target _ hy
  have h₁ := P.anchored_joint hT b hr l
  rw [h₁.int_actions hy Δ ds]
  have hs := Ioo_mem_nhdsGT (show 0 < r/100 by positivity)
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), IntegrableOn
      (fun u => actions Δ ds (P.anchored (positive G c Δ B t) b u m l) y)
      (shell (bs.length+1)) := by
    filter_upwards [hs] with t h₀
    have he := (((P.extend Δ B b h₀).eval_joint l hf).actions Δ ds).integrable hy
    apply Integrable.congr he
    filter_upwards [ae_restrict_mem (compact_shell (bs.length+1)).measurableSet]
      with u hu using P.action_eq hn hG Δ B b h₀ hu l hy ds
  have hm := integral_limit ((h₁.actions Δ ds).integrable hy) hi
    (P.anchored_limit hν hS h ht hn hd hG B hr b l hy ds)
  apply hm.congr'
  filter_upwards [hs] with t h₀
  have he := Displays.step hn hG hP hρ b h₀
  rw [actions_congr Δ ds (Displays.flux_eventually (bs := b::bs) he l hy)]
  change _ = actions Δ ds (fun z => ∫ u in shell (bs.length+1),
    (P.extend Δ B b h₀).eval (reading G c) u m l z) y
  rw [((P.extend Δ B b h₀).eval_joint l hf).int_actions hy Δ ds]
  exact setIntegral_congr_fun (compact_shell _).measurableSet
    fun _ hu => (P.action_eq hn hG Δ B b h₀ hu l hy ds).symm

theorem single_of_mixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : V.Degree p) (hG : V.Profile ν z G)
    (hw : Law punctured Δ (reading G c) (mixed G c Δ B)) :
    Single Δ 1 (reading G c) (split G c Δ B) := by
  have hT := Compact.active_regular hν hS h ht hn hd hG B
  have hfar : Global.Vanishes (mixed G c Δ B) := vanishes_mixed hν hS h ht hn hd hG B
  have hf : ∀ {m : ℕ} (l : Fin m → Fin 2) (y : Config 2 m),
      Function.Injective (withCenter y) → AnalyticAt ℝ (reading G c m l) y :=
    fun _ _ hy => hG.analytic_target _ hy
  refine ⟨one_pos,fun _ _ _ _ _ => rfl,?_⟩
  intro b bs ρ hρ _
  let r := ρ/64
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [displays hn hG Δ B bs (ρ := ρ/4) (r := r/4)
    (by positivity) (by unfold r; ring)] with w hP
  obtain ⟨P,hP⟩ := hP
  refine ⟨fun m l y => ∫ u in shell (bs.length+1), P.anchored (mixed G c Δ B) b u m l y,?_,?_⟩
  · intro m l y hy
    have hb := Beyond.wind hρ hy
    exact (differential_congr Δ b (Displays.flux_eventually hP l (hb.descend hr))).trans
      (P.boundary hw hT hfar hf b hr l hb)
  · intro ds m l y hy
    exact Displays.action_limit hP hν hS h ht hn hd hG hr rfl b ds l (Beyond.wind hρ hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
