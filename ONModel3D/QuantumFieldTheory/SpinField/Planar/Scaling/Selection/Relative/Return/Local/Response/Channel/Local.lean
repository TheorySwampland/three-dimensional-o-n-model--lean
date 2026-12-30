module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Jet
public import UniqueCFT.Analysis.Rigidity.Ward.LocalExpansion
public import UniqueCFT.Analysis.Rigidity.Ward.Contact
public import UniqueCFT.Analysis.Rigidity.Ward.Coefficient

/-! The local expansion of a correlation with one insertion near one of its labels, with
the same critical channel in every spectrum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open UniqueCFT.Rigidity.Arc (RealJet)

attribute [local instance] jetGroup jetSpace

open UniqueCFT.Rigidity.Profile (Vector place extend)
open UniqueCFT.Rigidity.Ward (pairAt nearby extendSlots LocalExpansion TripleExpansion)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Region separated positions columnLabel neutral kernel outputKernel)

variable {a M} {q : ℕ} {T e : ℝ} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)

/-- Combine the rows of a table with the entries of a column. -/
def tableRow (v : Model Q Δ m A) (T e : ℝ) (y : Fin r → Jet ℂ n) :
    LevelTable v r n T e →L[ℝ] (Band.EnergyIndex v T e → Jet ℂ n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X j => ∑ l, y l*X l j
      map_add' := fun X Y => by funext j; simp only [Pi.add_apply,mul_add,sum_add_distrib]
      map_smul' := fun t X => by
        funext j
        simp only [Pi.smul_apply,mul_smul_comm,← smul_sum,RingHom.id_apply] }

theorem tableRow_level (V : Spectrum s T) (e : ℝ) (y : Fin r → Jet ℂ n) (x : Vector) :
    tableRow v T e y (levelTable p w ψ u V e x) = levelRow p w ψ u V e x y := rfl

/-- The coefficients of one output level in a correlation. -/
def levelRead (V : Spectrum s T) (c : Fin q → Fin r → Jet ℂ n) (i : Fin q) (e : Levels v T)
    (x : Region q) : LevelTable v r n T e.1 →L[ℝ] Jet ℂ n :=
  (slotRows p w (lower a M ψ) V e.1 x c i).comp (tableRow v T e.1 (c i))

theorem level_total (V : Spectrum s T) (c : Fin q → Fin r → Jet ℂ n) (i : Fin q) (x : Region q) (y : Vector) :
    ∑ e : Levels v T, levelRead p w ψ V c i e x (levelTable p w ψ u V e.1 y) =
      ∑ e ∈ Band.levels v T, slotRows p w (lower a M ψ) V e x c i (levelRow p w ψ u V e y (c i)) := by
  let F (e : ℝ) := slotRows p w (lower a M ψ) V e x c i (levelRow p w ψ u V e y (c i))
  have h₁ : ∑ e : Levels v T, levelRead p w ψ V c i e x (levelTable p w ψ u V e.1 y) =
      ∑ e ∈ insert 3 (Band.levels v T), F e := sum_coe_sort (insert 3 (Band.levels v T)) F
  rw [h₁]
  by_cases h₃ : (3:ℝ) ∈ Band.levels v T
  · rw [insert_eq_of_mem h₃]
  · rw [sum_insert h₃]
    have h₄ : F 3 = 0 := by
      refine (slotRows_apply p w (lower a M ψ) V x c i _).trans (sum_eq_zero fun k _ => ?_)
      rw [sum_eq_zero fun j _ => (h₃ (Band.level_mem j)).elim,mul_zero]
    rw [h₄,zero_add]

theorem local_expansion (h : Available s) (c : Fin (q+1) → Fin r → Jet ℂ n) (i : Fin (q+1))
    {K : Set (Region (q+1))} (hK : IsCompact K) (hd : K ⊆ separated (q+1)) : ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ∀ V : Spectrum s T, LocalExpansion K (nearby (moreKernel a M p w (lower a M ψ) (q+1)) u c i)
        (levelRead p w ψ V c i) fun e => levelTable p w ψ u V e.1 := by
  obtain ⟨T₀,h₀⟩ := jet_expansion p w h ψ u c i hK hd
  refine ⟨T₀,fun T hT V => ?_⟩
  obtain ⟨ε₁,hε₁,C,hC,h₁⟩ := h₀ T hT V
  obtain ⟨ε₂,hε₂,h₂⟩ := near_separated i hK hd
  refine ⟨fun e => continuousOn_pi.mpr fun l => continuousOn_pi.mpr fun j =>
    legJet_continuous p h V j (neutral p w l),min ε₁ ε₂,C,lt_min hε₁ hε₂,hC,fun x hx => ⟨?_,fun y hy hy' => ?_⟩⟩
  · have hc : ContinuousOn (fun y : Vector => arcKernel a M p w (lower a M ψ) (q+1+1)
        (front (positions x i+y) x) (Fin.cons u c)) {y | 0 < ‖y‖ ∧ ‖y‖ < min ε₁ ε₂} :=
      (arc_smooth a M p w (lower a M ψ) h (Fin.cons u c)).continuousOn.comp
        ((front_continuous x).comp (continuous_const.add continuous_id)).continuousOn
          fun y hy => h₂ x hx y hy.1 (hy.2.trans_le (min_le_right _ _))
    refine hc.congr fun y _ => ?_
    exact more_extend a M p w (lower a M ψ) x _ c u
  · rw [level_total]
    have h₃ : nearby (moreKernel a M p w (lower a M ψ) (q+1)) u c i x y =
        arcKernel a M p w (lower a M ψ) (q+1+1) (front (positions x i+y) x) (Fin.cons u c) :=
      more_extend a M p w (lower a M ψ) x _ c u
    rw [h₃]
    exact h₁ x hx y hy (hy'.trans_le (min_le_left _ _))

set_option maxHeartbeats 800000 in
theorem triple_expansion (h : Available s) (x : Vector) (hx : x ≠ 0) (c c' : Fin r → Jet ℂ n) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ V : Spectrum s T, UniqueCFT.Rigidity.Ward.Expands
      (fun y => moreKernel a M p w (lower a M ψ) 2 (extend (pairAt x) y) (extendSlots ![c,c'] u))
        fun (e : Levels v T) y => levelRead p w ψ V ![c,c'] 0 e (pairAt x) (levelTable p w ψ u V e.1 y) := by
  obtain ⟨T₀,h₀⟩ := local_expansion (a := a) (M := M) (q := 1) p w ψ u h ![c,c'] 0
    (K := {pairAt x}) isCompact_singleton (Set.singleton_subset_iff.mpr (pair_region hx))
  refine ⟨T₀,fun T hT V => ?_⟩
  obtain ⟨δ,C,hδ,h₁⟩ := (h₀ T hT V).expands (Set.mem_singleton _)
  have h₂ (y : Vector) : nearby (moreKernel a M p w (lower a M ψ) (1+1)) u ![c,c'] 0 (pairAt x) y =
      moreKernel a M p w (lower a M ψ) 2 (extend (pairAt x) y) (extendSlots ![c,c'] u) := by
    change moreKernel a M p w (lower a M ψ) 2 (extend (pairAt x) (0+y)) _ = _
    rw [zero_add]
  refine ⟨δ,C,hδ,fun y hy hy' => ?_⟩
  have h₃ := h₁ y hy hy'
  rw [h₂] at h₃
  exact h₃

variable {p w ψ u}

theorem output_change (h : Available s) (V₃ : Spectrum s 3) (V : Spectrum s T)
    (j : Band.EnergyIndex v T 3) (P : Fin 2 → Label s) {x : Region 2} (hx : x ∈ separated 2) :
    outputKernel a M V j P x = ∑ k : Band.EnergyIndex v 3 3,
      V.entry a M j ((columnLabel V₃ 3 k).input 0)*outputKernel a M V₃ k P x := by
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,sub_eq_zero,map_sum]
  refine tendsto_nhds_unique (Smooth.output_tendsto a M V h j P L hx) ?_
  have hs := tendsto_finsetSum (univ : Finset (Band.EnergyIndex v 3 3)) fun k _ =>
    Smooth.output_tendsto a M V₃ h k P
      (L.comp (LinearMap.mulLeft ℝ (V.entry a M j ((columnLabel V₃ 3 k).input 0)))) hx
  refine hs.congr fun N => ?_
  have hc (y : Test) : V.entry a M j y = ∑ k : Band.EnergyIndex v 3 3,
      V.entry a M j ((V₃.layer 3).column k)*V₃.entry a M k y :=
    (V₃.dual 3).compatible (a.eval M) (a.eval_tail M) le_rfl le_rfl V₃.outside V₃.inside (V.dual 3) j y
  have h₀ (k : Band.EnergyIndex v 3 3) : (columnLabel V₃ 3 k).input 0 = (V₃.layer 3).column k := by
    change (V₃.layer 3).normalized 0 (Pi.single k 1) = _
    rw [Band.Frame.normalized_zero,Band.Frame.synth_apply,sum_eq_single_of_mem k (mem_univ k)]
    · rw [Pi.single_eq_same,one_smul]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi]
      exact zero_smul R ((V₃.layer 3).column i)
  simp only [h₀]
  rw [Smooth.output,hc,map_sum]
  rfl

/-- The critical channel reads the same in every spectrum. -/
theorem critical_change (h : Available s) (V₃ : Spectrum s 3) (V : Spectrum s T) (hT : 3 ≤ T)
    {x : Region (q+1)} (hx : x ∈ separated (q+1)) (c : Fin (q+1) → Fin r → Jet ℂ n) (i : Fin (q+1))
    {y : Vector} (hy : y ≠ 0) (c' : Fin r → Jet ℂ n) :
    slotRows p w (lower a M ψ) V₃ 3 x c i (levelRow p w ψ u V₃ 3 y c') =
      slotRows p w (lower a M ψ) V 3 x c i (levelRow p w ψ u V 3 y c') := by
  let Φ := Pair.jetRead a M (lower a M ψ)
  let E (j : Band.EnergyIndex v T 3) (k : Band.EnergyIndex v 3 3) := V.entry a M j ((columnLabel V₃ 3 k).input 0)
  have h₁ (l : Fin r) (j : Band.EnergyIndex v T 3) : legJet p w ψ u V j (neutral p w l) y =
      ∑ k, Φ (E j k)*legJet p w ψ u V₃ k (neutral p w l) y := by
    change ∑ i, u i*Φ (outputKernel a M V j _ _) = ∑ k, Φ (E j k)*∑ i, u i*Φ (outputKernel a M V₃ k _ _)
    simp only [output_change h V₃ V j _ (pair_region hy),map_sum,map_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
  have h₂ (j : Band.EnergyIndex v T 3) : levelRow p w ψ u V 3 y c' j =
      ∑ k, Φ (E j k)*levelRow p w ψ u V₃ 3 y c' k := by
    simp only [levelRow,h₁,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => mul_left_comm _ _ _
  rw [slotRows_apply,slotRows_apply]
  refine sum_congr rfl fun k _ => congrArg _ ?_
  have h₃ (j : Band.EnergyIndex v 3 3) : Φ (kernel a M (slotLabels p w i (columnLabel V₃ 3 j) k) x) =
      ∑ j', Φ (E j' j)*Φ (kernel a M (slotLabels p w i (columnLabel V 3 j') k) x) := by
    have hu (A₀ B₀ : Label s) : Function.update (slotLabels p w i B₀ k) i A₀ = slotLabels p w i A₀ k := by
      funext l
      by_cases hl : l = i
      · subst l
        rw [Function.update_self]
        simp only [slotLabels,↓reduceDIte]
      · rw [Function.update_of_ne hl]
        simp only [slotLabels,hl,↓reduceDIte]
    have h₄ : kernel a M (Function.update (slotLabels p w i (columnLabel V₃ 3 j) k) i (columnLabel V₃ 3 j)) x =
        ∑ j' : Band.EnergyIndex v T 3, E j' j*kernel a M (Function.update
          (slotLabels p w i (columnLabel V₃ 3 j) k) i (columnLabel V 3 j')) x :=
      kernel_label a M h (slotLabels p w i (columnLabel V₃ 3 j) k) i V (columnLabel V₃ 3 j) hT hx
    simp only [hu] at h₄
    rw [h₄,map_sum]
    exact sum_congr rfl fun j' _ => map_mul _ _ _
  change ∑ j, _*Φ (kernel a M (slotLabels p w i (columnLabel V₃ 3 j) k) x) = ∑ j, _*Φ _
  simp only [h₃,h₂,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j' _ => sum_congr rfl fun j _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
