module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Word.Copy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Tauto

/-! Transfer the four lists of a marked word to two separated
copies. Each double mark and each ordinary mark in the second
copy is put on the opposite side. The two exceptional marks and
their images are kept out of the separated center list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Reflection

open MeasureTheory NonGaussian
open NonGaussian.Dipole.Label (Far)
open NonGaussian.NearLeg.Label (far_ne)
open NonGaussian.Threshold (axial)
open NonGaussian.Relative.Weak (State)
open NonGaussian.Bridge.Arm (labels)
open Scaling.Thermal.Length.Return (Active)
open Moment (leftWord labels_join)

variable {X Y P N T : List Site} {a d : Site} {D : Finset Site}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {C W : ℝ}
    {F : Site → Site} {s r : ℕ}

private theorem lift_relation {Q : Site → Site → Prop} {U V : List Site}
    (hfar : ∀ x ∈ D, ∀ y ∈ D, Far s x (F y))
    (hu : ∀ z ∈ U, z ∈ D) (hv : ∀ z ∈ V, z ∈ D)
    (hl : ∀ x y, Far s x y → Q x y)
    (hf : ∀ x y, Q x y → Q (F x) (F y))
    (h : ∀ x ∈ U, ∀ y ∈ V, Q x y) :
    ∀ x ∈ U ++ U.map F, ∀ y ∈ V ++ V.map F, Q x y := by
  intro x hx y hy
  rcases List.mem_append.mp hx with hx|hx
  · rcases List.mem_append.mp hy with hy|hy
    · exact h x hx y hy
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hy
    exact hl _ _ (hfar x (hu _ hx) v (hv _ hv'))
  obtain ⟨u,hu',rfl⟩ := List.mem_map.mp hx
  rcases List.mem_append.mp hy with hy|hy
  · exact hl _ _ (hfar y (hv _ hy) u (hu _ hu')).symm
  obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hy
  exact hf u v (h u hu' v hv')

private theorem center_perm (F : Site → Site) (X Y T : List Site) :
    ((X ++ Y.map F) ++ (Y ++ X.map F) ++ (T ++ T.map F)).Perm
      ((X++Y++T) ++ (X++Y++T).map F) := by
  apply List.perm_iff_count.mpr
  intro x
  simp only [List.map_append,List.count_append]
  omega

private theorem ordinary_perm (F : Site → Site) (h : (P++N).Perm (a::d::T)) :
    ((P ++ N.map F) ++ (N ++ P.map F)).Perm
      (([a,d] ++ [a,d].map F) ++ (T ++ T.map F)) := by
  have h₁ : ((P ++ N.map F) ++ (N ++ P.map F)).Perm ((P++N) ++ (P++N).map F) := by
    apply List.perm_iff_count.mpr
    intro x
    simp only [List.map_append,List.count_append]
    omega
  refine (h₁.trans (h.append (h.map F))).trans ?_
  change (([a,d]++T) ++ ([a,d]++T).map F).Perm _
  apply List.perm_iff_count.mpr
  intro x
  simp only [List.map_append,List.count_append]
  omega

private theorem transport (hF : Isometry F) {u v : Site} (h : Far s u v) :
    Far s (F u) (F v) := by
  rwa [Far,hF.dist_eq]

/-- The layout needed by the free-state estimate, including the
two-point prices for all pairs between the exceptional marks. -/
theorem mirror_layout (hν : Active ν) (hr : 0 < r) (hs : 72*r ≤ s)
    (hF : Isometry F) (hfar : ∀ x ∈ D, ∀ y ∈ D, Far s x (F y))
    (hpair : ∀ x y, twoPoint ν (F x-F y) = twoPoint ν (x-y))
    (h : Moment.Pattern X Y T a d r s) (hp : (P++N).Perm (a::d::T))
    (hw : axial ν r ≤ W) (hd : twoPoint ν (d-a) ≤ W)
    (hmem : ∀ z ∈ X++Y++P++N, z ∈ D) :
    let L := (X ++ Y.map F) ++ (Y ++ X.map F) ++ (T ++ T.map F)
    let U := [a,d] ++ [a,d].map F
    L.Pairwise (Far s) ∧ U.Nodup ∧
      ((P ++ N.map F) ++ (N ++ P.map F)).Perm (U ++ (T ++ T.map F)) ∧
      (∀ u ∈ U, ∀ v ∈ L, Far (2*r) u v) ∧
      ∀ u ∈ U, ∀ v ∈ U, u ≠ v → twoPoint ν (u-v) ≤ W := by
  intro L U
  rw [List.append_assoc (X++Y)] at hmem
  have hU (z : Site) (hz : z ∈ [a,d]) : z ∈ D :=
    hmem z (List.mem_append_right _ (hp.mem_iff.mpr
      (show z ∈ [a,d]++T from List.mem_append_left _ hz)))
  have hL (z : Site) (hz : z ∈ X++Y++T) : z ∈ D := by
    rcases List.mem_append.mp hz with hx|ht
    · exact hmem z (List.mem_append_left _ hx)
    exact hmem z (List.mem_append_right _ (hp.mem_iff.mpr
      (show z ∈ [a,d]++T from List.mem_append_right _ ht)))
  have hperm := center_perm F X Y T
  have hroot : [a,d].Nodup := by simpa using h.apart
  refine ⟨?_,?_,ordinary_perm F hp,?_,?_⟩
  · refine hperm.symm.pairwise (List.pairwise_append.mpr
      ⟨h.order,List.pairwise_map.mpr (h.order.imp (fun {_ _} hh => transport hF hh)),?_⟩) Far.symm
    intro u hu v hv
    obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hv
    exact hfar _ (hL _ hu) _ (hL _ hw')
  · refine List.nodup_append.mpr ⟨hroot,hroot.map hF.injective,?_⟩
    intro x hx z hz he
    obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hz
    exact far_ne (by omega : 0 < s) (hfar _ (hU _ hx) _ (hU _ hy')) he
  · have ht (u : Site) (hu : u ∈ [a,d]) (v : Site) (hv : v ∈ X++Y++T) : Far (2*r) u v := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl
      · exact (h.left v hv).mono (by omega)
      exact (h.right v hv).mono (by omega)
    exact fun u hu v hv => lift_relation hfar hU hL
      (Q := Far (2*r)) (fun _ _ he => he.mono (by omega))
      (fun _ _ => transport hF) ht u hu v (hperm.mem_iff.mp hv)
  · refine lift_relation hfar hU hU (Q := fun u v => u ≠ v → twoPoint ν (u-v) ≤ W) ?_ ?_ ?_
    · intro u v hv _
      refine le_trans ?_ hw
      apply hν.magnetic_order.le_axis
      rw [← dist_eq_norm]
      exact hv.mono (by omega)
    · intro u v hv hn
      rw [hpair]
      exact hv (fun he => hn (congrArg F he))
    · intro u hu v hv hn
      have ha : twoPoint ν (a-d) ≤ W := by rw [← neg_sub,hν.twoPoint_neg]; exact hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
        first | exact hd | exact ha | exact (hn rfl).elim

theorem mirror_read {J : State}
    (hc : ∀ U V : List Site, U.length = V.length → (∀ x ∈ U, x ∈ D) → (∀ y ∈ V, y ∈ D) →
      J.read (labels U / labels V) ^ 2 ≤
        C * Dipole.corr ν (labels (U ++ V.map F) / labels (V ++ U.map F)))
    (hb : 2*X.length+P.length = 2*Y.length+N.length)
    (hmem : ∀ z ∈ X++Y++P++N, z ∈ D) :
    J.read (leftWord X Y P N)^2 ≤ C * Dipole.corr ν
      (leftWord (X ++ Y.map F) (Y ++ X.map F) (P ++ N.map F) (N ++ P.map F)) := by
  have h := hc (X++X++P) (Y++Y++N) (by simp only [List.length_append]; omega)
    (fun z hz => hmem z (by
      simp only [List.mem_append,or_self] at hz ⊢
      tauto))
    (fun z hz => hmem z (by
      simp only [List.mem_append,or_self] at hz ⊢
      tauto))
  have h₁ : labels (X++X++P) / labels (Y++Y++N) = leftWord X Y P N := by
    simp only [leftWord,labels_join,sq]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel
  have h₂ : labels ((X++X++P) ++ (Y++Y++N).map F) /
      labels ((Y++Y++N) ++ (X++X++P).map F) =
      leftWord (X ++ Y.map F) (Y ++ X.map F) (P ++ N.map F) (N ++ P.map F) := by
    simp only [leftWord,List.map_append,labels_join,sq]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel
  rwa [h₁,h₂] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Reflection
end
