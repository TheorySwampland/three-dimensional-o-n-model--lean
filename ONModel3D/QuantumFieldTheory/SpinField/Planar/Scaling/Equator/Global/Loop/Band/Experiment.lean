module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Band.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Flux

/-! The source loop on a fixed field. Its vacuum reading comes
from the same angular column used to normalize the measurements
at each radius ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Band

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop.Ratio (Measurement radius Tests)


variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {K : Set X} {P : X} {S : ℝ → X → X}
    {δ m : X → ℝ} {V : ℕ → ℝ → ℝ → ℝ} {H : ℕ → ℝ → ℝ}
    {F : Finset Sweep.Site → ℝ} {r : ℕ → ℝ} {I : Set ℝ} {η : Point → ℝ}
    {U : ℝ → ℝ → ℝ} {τ : Response} {M A f : ℝ}

theorem experiment (a : Measurement F r I)
    (hy : Trajectory Y K) (hi : Increment K S m δ) (hv : PairLimit Y K S m V)
    (hc : AngularLimit Y K S m H) (hP : P ∈ fixed K S)
    (hs : StripEntropy F M) (ha : a.Budget A) (hr : Tests Y K S δ V P I a.reading)
    (hw : Weight η) (hp : tsupport η ⊆ patch) (hk : MapsTo radius (tsupport η) I)
    (hnn : 0 ≤ η) (he : Expansion η U f)
    (hm : ∀ᶠ T in atTop, Variation η U τ T)
    {C D : ℝ → ℝ} (ht : Tube (coarse a η U τ) (entry a η τ) C D) :
    Nonempty (Experiment Y H P f) := by
  obtain ⟨t,ht',hY⟩ := (hy.mem P).mp hP.1
  obtain ⟨R,hR⟩ := hc
  obtain ⟨q,hq,hl,hu⟩ := hR t P hP.1 ht' hY 0
  rw [hP.2] at hl hu
  have hq' : Window.ReadingLimit H t 0 (m P) := (le_antisymm hu hl) ▸ hq
  have hb := latitude_limit a hs ha (hr.averaged hy hi hv hP) hw hp hk hnn he hm
  exact ⟨⟨t,m P,η,_,_,_,_,_,ht',hY,hq',hw,ht,hb,he⟩⟩

/-- Match the sign of the constant using only measurements at
the stated source strength and the finite angular meshes. -/
theorem identify (a : Measurement F r I)
    (hy : Trajectory Y K) (hi : Increment K S m δ) (hv : PairLimit Y K S m V)
    (hP : P ∈ fixed K S)
    (hs : StripEntropy F M) (ha : a.Budget A) (hr : Tests Y K S δ V P I a.reading)
    (hw : Weight η) (hp : tsupport η ⊆ patch) (hk : MapsTo radius (tsupport η) I)
    (hnn : 0 ≤ η)
    {c ε : ℝ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hu : ∀ᶠ T in atTop, ContinuousOn (U T) (Icc (2/5) (11/5)) ∧
      ∀ s ∈ Icc (2/5 : ℝ) (11/5), |U T s - (f + c T * sin s)| ≤ ε T)
    (hm : ∀ᶠ T in atTop, Variation η U τ T)
    {μ D : ℝ → ℝ} {B C q : ℝ} (hμ : Tendsto μ atTop atTop)
    (hC : 0 ≤ C) (hq : 0 < q) (hq' : q ≤ 1)
    (hj : ∀ᶠ T in atTop, Integrable (coarse a η U τ T))
    (hh : Tendsto (fun T => ∫ z, |coarse a η U τ T z|) atTop (𝓝 0))
    (hd : ∀ᶠ T in atTop, ∀ᶠ n in atTop, ∀ l ∈ Finset.Ioc (4*n) (12*n),
      Integrable (entry a η τ T n l) ∧
        Nonempty (Pressure.Sweep (μ T) B C q (D T) (arc n) (∫ z, |entry a η τ T n l z|))) :
    m P = -f := by
  have hx := hw.expansion hp he hu
  have hl := latitude_limit a hs ha (hr.averaged hy hi hv hP) hw hp hk hnn hx hm
  have ht := Pressure.tube hμ hC hq hq' hj hh hd
  exact ht.value hw hl (hx.add_const hw (m P))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Band
end
