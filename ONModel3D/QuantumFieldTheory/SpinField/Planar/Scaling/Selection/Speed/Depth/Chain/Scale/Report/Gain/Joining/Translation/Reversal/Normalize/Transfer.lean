module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Analytic

/-! Continue a common real normalization after cross multiplication. The analytic functions include the full support powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize

open Reference Finset Filter Metric
open scoped Classical Topology

variable {U : Finset Site} {t : ℂ} {s : ℝ}
    {D P : ℂ → ℂ} {a : ℝ → ℂ} {u : ℝ → Finset Site → ℂ}
    {G L : ℂ → Finset Site → ℂ} {g f : Finset Site → ℂ}

structure Represents (U : Finset Site) (s : ℝ) (a : ℝ → ℂ)
    (D : ℂ → ℂ) (G : ℂ → Finset Site → ℂ) : Prop where
  physical : ∀ z ∈ ball (0:ℂ) s, AnalyticAt ℂ D z
  table : ∀ z ∈ ball (0:ℂ) s, Local z U G
  axis : ∀ᶠ x : ℝ in 𝓝[≠] 0, total U G x = D x / a x

def Restores (U : Finset Site) (t : ℂ) (G : ℂ → Finset Site → ℂ)
    (g : Finset Site → ℂ) : Prop :=
  ∀ X ⊆ U, G t X = t^X.card * g X

theorem Restores.sum (h : Restores U t G g) : total U G t = evaluate t g U :=
  sum_congr rfl fun X hX => h X (mem_powerset.mp hX)

theorem Restores.empty (h : Restores U t G g) : G t ∅ = g ∅ := by
  simpa using h ∅ (empty_subset U)

theorem Represents.of_div
    (hd : ∀ z ∈ ball (0:ℂ) s, AnalyticAt ℂ D z)
    (hg : ∀ z ∈ ball (0:ℂ) s, Local z U G)
    (hu : ∀ᶠ x : ℝ in 𝓝[≠] 0, D x = evaluate (x:ℂ) (u x) U)
    (he : ∀ X ⊆ U, ∀ᶠ x : ℝ in 𝓝[≠] 0, G x X = (x:ℂ)^X.card * (u x X / a x)) :
    Represents U s a D G := by
  refine ⟨hd,hg,?_⟩
  filter_upwards [hu,(eventually_all_finset U.powerset).mpr
    (fun X hX => he X (mem_powerset.mp hX))] with x hx h
  rw [hx,evaluate,Finset.sum_div]
  refine sum_congr rfl fun X hX => ?_
  rw [h X hX,smul_eq_mul,mul_div_assoc]

theorem punctured {p q : ℂ → ℂ} (hs : 0 < s)
    (hp : ∀ z ∈ ball (0:ℂ) s, AnalyticAt ℂ p z)
    (hq : ∀ z ∈ ball (0:ℂ) s, AnalyticAt ℂ q z)
    (he : ∀ᶠ x : ℝ in 𝓝[≠] 0, p x = q x) :
    Set.EqOn p q (ball (0:ℂ) s) :=
  AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hp hq
    (convex_ball (0:ℂ) s).isPreconnected (mem_ball_self hs)
    (Acceleration.Order.real_tendsto.frequently he.frequently)

theorem Represents.cross (h : Represents U s a D G) (h' : Represents U s a P L)
    (hs : 0 < s) (ht : t ∈ ball (0:ℂ) s) :
    P t * total U G t = total U L t * D t := by
  refine punctured (p := fun z => P z * total U G z) (q := fun z => total U L z * D z)
    hs (fun z hz => (h'.physical z hz).mul (total_regular (h.table z hz)))
    (fun z hz => (total_regular (h'.table z hz)).mul (h.physical z hz)) ?_ ht
  filter_upwards [h.axis,h'.axis] with x hx hx'
  rw [hx,hx',← mul_div_assoc,div_mul_eq_mul_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize
end
