module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Charged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Fold

/-! A folded packet at zero auxiliary field consists of two
independent copies of the active lattice row. The singleton comparison
is uniform for one moving insertion near its center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation Stress.Fusion
open Collision.Ring (spinUnit factor link Stack)
open Harmonic.Spatial (index point)
open Stress.Fusion.Charge (reading representative_limit)
open Length.Return (Path Active Control)
open Bond (price)
open scoped Topology

open Collision.Replica (tags)
open Collision.Replica.Probe (assign)
open Collision.Replica.Gate (pack)
open Collision.Ring (Gauge)
open Collision.Odd (singleAt blend normalAt)
open Stress.Fusion.Odd (shrink sites sites_length packet cost normalized)

variable {ν : State}

theorem single_empty (hν : Active ν) (z : UnitFn) (k : ℕ) (Γ : Gauge) (R : ℝ)
    (P N : List Site) (p : Site) : singleAt Stack.empty ν z k Γ R P N p =
      blend (Cloud.site ν z k) [p] [] [] [] P N / normalAt Γ R N.length := by
  simp only [singleAt, Collision.Odd.foldedAt, Collision.Odd.avg, Length.Return.Odd.read_empty hν,
    Terminal.tags_append, blend]
  rfl

theorem packet_empty (hν : Active ν)
    (z : UnitFn) (k : ℕ) (Γ : Gauge) (R : ℝ) (P N : List Site) (u : ℝ) (A B : List Site) :
    packet Stack.empty ν z k Γ R P N u A B =
      blend (Cloud.site ν z k) A B [] [] P N / normalAt Γ R N.length /
        Γ.rate u ^ B.length / cost B.length := by
  have ht (A : List Site) : tags true (pack A) = A := by
    simpa only [List.nil_append,show tags true ([] : Replica.Free.Legs) = [] from rfl]
      using Replica.Gate.tags_true_pack [] A
  have hf (A : List Site) : tags false (pack A) = [] :=
    Replica.Gate.tags_false_pack [] A
  simp only [packet,Collision.Odd.foldedAt, Collision.Odd.avg,
    Length.Return.Odd.read_empty hν,Terminal.tags_append,blend,ht,hf]


variable {ν : Path} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ} {u : ℕ → ℕ}
    {A B P N P' N' : List (Point 2)} {m n : ℕ}

namespace Sample

variable (h : Sample ν z K Δ c u)

include h in
theorem folded {v : ℕ → ℕ} (hv : Tendsto v atTop (map u atTop))
    (hs : ((A ++ P) ++ (B ++ N)).Nodup) {j : ℕ → Point 2 → Site}
    (hj : ∀ y, Tendsto (fun i => point (v i) (j i y)) atTop (𝓝 y)) :
    Tendsto (fun i => blend (Cloud.site (ν (v i)) z (v i)) (A.map (j i)) (B.map (j i)) [] []
        (P.map (j i)) (N.map (j i))) atTop (𝓝 (Fold.value (reading K c) A B P N)) := by
  have he (i : ℕ) : blend (Cloud.site (ν (v i)) z (v i)) (A.map (j i)) (B.map (j i)) [] []
      (P.map (j i)) (N.map (j i)) =
      blend (fun p q => Cloud.site (ν (v i)) z (v i) (p.map (j i)) (q.map (j i))) A B [] [] P N :=
    Collision.Odd.blend_map _ _ A B [] [] P N
  simp_rw [he]
  simp only [Fold.value,blend,List.nil_append]
  refine Tendsto.div_const (tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun τ _ => ?_) _
  have he (b : Bool) : ((A ++ tags b (assign P σ)) ++ (B ++ tags b (assign N τ))).Nodup :=
    ((List.Sublist.refl A).append (Fold.tags_sublist _ b σ) |>.append
      ((List.Sublist.refl B).append (Fold.tags_sublist _ b τ))).nodup hs
  have hf : (tags false (assign P σ) ++ tags false (assign N τ)).Nodup :=
    (List.Sublist.append (List.sublist_append_right _ _)
      (List.sublist_append_right _ _)).nodup (he false)
  exact (h.moving hv (he true) hj).mul (h.moving hv hf hj)

theorem single {v : ℕ → ℕ} (hv : Tendsto v atTop (map u atTop))
    (hs : (0 :: (P ++ N)).Nodup) (H : ℝ) {p : ℕ → Site}
    (hp : Tendsto (fun i => point (v i) (p i)) atTop (𝓝 0)) :
    Tendsto (fun i => singleAt Stack.empty (ν (v i)) z (v i) (price Δ h.late) H
      (P.map (index (v i))) (N.map (index (v i))) (p i)) atTop
      (𝓝 (Fold.one (reading K c) Δ H P N)) := by
  classical
  let j (i : ℕ) (y : Point 2) := if y = 0 then p i else index (v i) y
  have hj (y : Point 2) : Tendsto (fun i => point (v i) (j i y)) atTop (𝓝 y) := by
    by_cases hy : y = 0
    · subst y
      simpa only [j,ite_true] using hp
    simpa only [j,hy,ite_false,Function.comp_def] using (representative_limit y).comp (hv.mono_right h.late)
  have he (i : ℕ) (X : List (Point 2)) (hx : X ⊆ P ++ N) :
      X.map (j i) = X.map (index (v i)) := by
    refine List.map_congr_left fun y hy => ite_eq_right ?_
    rintro rfl
    exact (List.nodup_cons.mp hs).1 (hx hy)
  have hi : (([0] ++ P) ++ ([] ++ N)).Nodup := hs
  refine ((h.folded hv hi hj).div_const (factor Δ H ^ N.length)).congr fun i => ?_
  rw [single_empty (h.control.free (v i)),List.length_map,
    he i P (List.subset_append_left _ _),he i N (List.subset_append_right _ _)]
  simp only [List.map_cons,List.map_nil,j,ite_true]
  rfl

theorem uniform (hs : (0 :: (P ++ N)).Nodup) (H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ k in map u atTop, ∀ p, ‖point k p‖ ≤ δ →
      |singleAt Stack.empty (ν k) z k (price Δ h.late) H
        (P.map (index k)) (N.map (index k)) p - Fold.one (reading K c) Δ H P N| ≤ ε := by
  by_contra hn
  let R (k : ℕ) (p : Site) := singleAt Stack.empty (ν k) z k (price Δ h.late) H
    (P.map (index k)) (N.map (index k)) p
  let L := Fold.one (reading K c) Δ H P N
  have hb (i : ℕ) : ∃ j ≥ i, ∃ p, ‖point (u j) p‖ ≤ 1 / (i+1:ℝ) ∧ ε < |R (u j) p - L| := by
    by_contra he
    push Not at he
    exact hn ⟨1/(i+1:ℝ),by positivity,eventually_map.mpr (eventually_atTop.mpr ⟨i,he⟩)⟩
  choose w hw p hp hh using hb
  have hv : Tendsto (u ∘ w) atTop (map u atTop) :=
    (show Tendsto u atTop (map u atTop) from le_rfl).comp (tendsto_atTop_mono hw tendsto_id)
  have hp' : Tendsto (fun i => point ((u ∘ w) i) (p i)) atTop (𝓝 0) :=
    squeeze_zero_norm hp tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp (h.single hv hs H hp') ε hε).exists
  rw [Real.dist_eq] at hi
  exact (hh i).not_ge hi.le

theorem packet_limit {s : ℝ} (hs : ((shrink s A ++ P) ++ (shrink s B ++ N)).Nodup)
    (H D : ℝ) :
    Tendsto (fun k => packet Stack.empty (ν k) z k (price Δ h.late) H
      (P.map (index k)) (N.map (index k)) (s * D) (sites k s A) (sites k s B)) (map u atTop)
      (𝓝 (normalized (reading K c) Δ H D P N A B s)) := by
  rw [tendsto_map'_iff]
  have ht := h.folded (v := u) le_rfl hs (j := fun i => index (u i))
    (fun y => (representative_limit y).comp h.late)
  refine (((ht.div_const (factor Δ H ^ N.length)).div_const
    (factor Δ (s * D) ^ B.length)).div_const (cost B.length)).congr fun i => ?_
  rw [Function.comp_apply,packet_empty (h.control.free (u i)),List.length_map,sites_length]
  rfl

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end
