module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Finite.Scaled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Opening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every resolved shell in one measured experiment satisfies the same local replacement estimate on all larger free cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

namespace Entry

open Critical Reference
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Layout (Placed Schedule budget core cover pin span sensor point diameter)
open Network
open Network.Diagram (Branch Chain)
open Magnetic.Word.Geometry (scene Allowed)
open Network.Flow.Mark (Book)

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [Nonempty A]
    {m j : ℕ} {K : Channel (width m) A}
    {N B g d k : ℕ} {p : Site} {R ρ : Spacing} {κ : Type} {F : Flow.Frame κ}
    {book : Book κ} {t : F.Tone} {i : Chain (Contact.form t)}
    {u : Cut.Atom (Contact.form t)} {r δ η ε : ℝ}
local notation "W" => box (Survey.extentBox m j)
variable {M : Model (↥(box (Survey.extentBox m j)) → A)}

open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Recovery.Layer.Band.Tree (iterate)
open Recovery.Layer.Band (domain)
open Meet.Terminal (rule)
open Filter Real
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} [MeasurableSpace A]
    [MeasurableSingletonClass A] {L : ℕ}

def Resolved (ν : ProbabilityMeasure (SpinConfiguration 2)) (j N n₀ : ℕ) (δ : ℝ) :=
  ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m L : ℕ} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    (P : Sensor A 0 L) (Q : Model (↥(box (Survey.extentBox m j)) → A)),
    Repeated L P.read → Measured P ν Q →
    (∀ t, t+1 ≤ j → ∀ H ≥ 4, (iterate (rule hc) P t).output.Small H (domain H) δ) →
    ∀ {d n : ℕ} {p y : Site} (h : Placed m N j d p),
      Layout.Aligned L d n p y → n₀ ≤ n →
      ∀ {I : Type} [Fintype I] {V : Kernel (↥(box (Survey.extentBox m j)) → A) I},
        V.Uses ↑(Layout.inner m (j^N) d p) →
        Residual Q (sample K (Layout.report m (j^N) d p) (h.within hc)) V P y n
          (exp (-((j:ℝ)^2)))

end Entry

namespace Entry

open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Recovery.Layer.Band.Tree (iterate)
open Recovery.Layer.Band (domain)
open Meet.Terminal (rule)
open Filter Real Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Layout (Placed depth origin reach)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem resolved_at (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∃ k n₀ : ℕ, 0 < k ∧ ∀ N ≥ k, ∀ᶠ j : ℕ in atTop, Resolved ν j N n₀ δ := by
  obtain ⟨δ,hδ,k,n₀,hk,he⟩ := Transfer.ring hν
  refine ⟨δ,hδ,k,n₀,hk,fun N hN => ?_⟩
  filter_upwards [he,eventually_ge_atTop 4] with
    j hj h₀ A _ _ _ _ m L K hc P Q hr hm hs d n p y h ha hn I _ V hv b hb f hf
  let H := Layout.reach m (j^N) d
  have hH : j^k ≤ H :=
    (Nat.pow_le_pow_right (by omega : 0 < j) (by omega : k ≤ 4*N)).trans
      (h.gap.trans (Nat.sub_le _ _))
  have h₁ : 4 ≤ H := h₀.trans ((le_self_pow₀ (by omega) hk.ne').trans hH)
  have hi := prediction_interior P hc hr (h.within hc) hv Q hm hν h.room ha hf
  have he := (hj _ _ _ hH (hs _ h.stop_le H h₁) (hn.trans hb) hb _ hi).2
  unfold bias Kernel.recentered
  have hz := report_placed P hc hr (h.within hc) y
  simp_rw [hz]
  exact he

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
