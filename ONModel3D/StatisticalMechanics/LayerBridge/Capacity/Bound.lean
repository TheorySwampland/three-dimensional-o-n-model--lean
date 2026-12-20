module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Allowed
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Corner
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Identity
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Source

/-! The two-source capacity estimate on a finite graph,
ising-ii/center.md, lines 29–35 and os/vector/shell.md, lines 29–44.
Any admissible external field or quadratic weight fixed by the local
turns may remain in the integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open Filter
open scoped Topology

open MeasureTheory LeeYang
open PhaseDiagram
open PhaseDiagram.Infrared (Generator planeGenerator)
open PhaseDiagram.Length (pole)
open scoped InnerProductSpace

variable {I E : Type*} {N : ℕ+} {a j : Fin N} {r f g : I → ℝ} {s t : ℝ}
    {H U : (I → Spin N) → ℝ}

variable [Fintype I] [Fintype E] (u v : E → I) {J : E → ℝ}

theorem transverse_le (hJ : ∀ e, 0 ≤ J e) (haj : a ≠ j)
    (hU : Continuous U) (hfix : Fixed a j U)
    (hf : ∀ i, r i * f i = f i) (hg : ∀ i, r i * g i = 0) (t s : ℝ) :
    t * s * covariance (field u v J j f g t s U) (projection f a) (projection g a) ≤
      cost u v J r := by
  have hh := continuous_field u v J j f g t s hU
  have hc := continuous_current u v J a j r
  have hr := continuous_response u v J a j r
  have ha := changes_local_transverse haj (f := f) (r := fun _ => 1) (by simp)
  have he := capacity_identity hh (continuous_projection f j) (continuous_projection f a)
    (continuous_projection g a) hc hr (changes_global u v J haj f g t s hfix)
    ha (changes_local u v J haj t s hfix hf hg) (changes_local_transverse haj hf)
    (changes_current u v J a j r)
  rw [he]
  exact (sub_le_self _ (variance_nonneg hh hc)).trans
    (mean_le hh hr (response_le u v hJ haj r))

theorem longitudinal_le (hJ : ∀ e, 0 ≤ J e) (haj : a ≠ j)
    (hU : Allowed a U) (hfix : Fixed a j U)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hf' : ∀ i, r i * f i = f i) (hg' : ∀ i, r i * g i = 0)
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    t * s * |covariance (field u v J j f g t s U) (projection f j) (projection g j)| ≤
      cost u v J r := by
  have hc := (admit_field u v hJ haj f g t s hU).abs_covariance_le haj hf hg
  exact (mul_le_mul_of_nonneg_left hc (mul_nonneg ht hs)).trans
    (transverse_le u v hJ haj hU.admits.1 hfix hf' hg' t s)

theorem pressure_bound (hJ : ∀ e, 0 ≤ J e) (haj : a ≠ j)
    (hU : Allowed a U) (hfix : Fixed a j U)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hf' : ∀ i, r i * f i = f i) (hg' : ∀ i, r i * g i = 0)
    {A l M : ℝ} (hA : (∑ i, |f i|) ≤ A) (hA' : (∑ i, |g i|) ≤ A)
    (hl : 0 < l) (hm : l ≤ M) :
    let P := pressure u v J j f g U
    |P 0 0 + P M M - P l M - P M l| ≤
      cost u v J r * (Real.log M - Real.log l)^2 + A * (l+l) :=
  pressure_rectangle u v J j hA hA' hU.admits.1
    (fun _ _ ht hs => longitudinal_le u v hJ haj hU hfix hf hg hf' hg' ht.le hs.le) hl hm

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
