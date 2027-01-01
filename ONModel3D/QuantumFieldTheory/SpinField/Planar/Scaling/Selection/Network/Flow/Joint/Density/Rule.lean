module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Refine

/-! A scalar target satisfying the same three local equations as the
motor. Their coefficients use only the diagram, the clamp and the climb. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period
open Flow.Room (Opening Opens tag SoundAt Terminal focus)
open Mark (Trace)
open Flow.Frame (Place)

variable {κ J τ : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {N : Tuning κ}
    (u : Wide) (x : (Fin r → ℝ) → Table.Map F.Tone)
    (Z : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient Z M) J) (T : Fin r → J)
    (H : Family → Sphere → J)

local notation "R₀" => Trace.diagram (Trace.jet Z M) o u x

def Closes (K : F.Quantity o (Fin F.ends.count × Fin F.ends.count)) : Prop :=
  ∀ {n : ℕ} {a : Family × Sphere}, tag a ∈ F.blocked →
    Opening F F.bound (Opens F F.bound n) a →
      ∀ k : Bool, tag a ∈ cond k F.interior F.interiorᶜ →
        H a.1 a.2 = H (F.dropped (tag a)).1 a.2 -
          ∑ q : Fin F.ends.count × Fin F.ends.count,
            π (read o u x Z M K q) * π (R₀ (F.closed (cond k q.2 q.1) (!k) (tag a))) *
              H (F.closed (cond k q.1 q.2) k (tag a)) a.2

def Refines (N : Tuning κ) (L : F.Quantity o ℕ) : Prop :=
  ∀ {a : Family × Sphere}, SoundAt F N F.bound a → F.touched (tag a) ≠ 0 →
    H a.1 a.2 =
      algebraMap ℝ J (((F.finer N.finer).val⁻¹)^(F.touched (tag a)-1)) *
        π (read o u x Z M L (F.touched (tag a)-1)) *
          H (F.yielded N.finer (tag a)).1 a.2

variable {u x H} {E₀ : F.Quantity o (Place r)}
    (K : F.Quantity o (Fin F.ends.count × Fin F.ends.count)) (hk : K.weight = Weight.one)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (he : E₀.weight = F.placed r)
    (ht : ∀ {a : Family × Sphere}, Terminal F F.bound a →
      atPlace u x Z M π T E₀ a = H a.1 a.2)
    (hc : Closes u x Z M π H K)

include hx h₀ he ht hc in
theorem opened (h : 1 ≤ F.bound) {n : ℕ} {a : Family × Sphere} (ha : Opens F F.bound n a) :
    atPlace u x Z M π T (F.opened E₀ K hk n) a = H a.1 a.2 := by
  classical
  induction n generalizing a with
  | zero => exact ht ha
  | succ n ih =>
    rw [Opens] at ha
    split_ifs at ha with hb
    · obtain ⟨k,hk'⟩ : ∃ k : Bool, tag a ∈ cond k F.interior F.interiorᶜ := by
        by_cases h' : tag a ∈ F.interior
        · exact ⟨true,h'⟩
        exact ⟨false,h'⟩
      rw [branch K hk hx h₀ Z M π T n he hb ha hk',hc hb ha k hk']
      exact congrArg₂ (· - ·) (ih ha.dropNext) (Finset.sum_congr rfl fun q _ =>
        congrArg (_ * ·) (ih (ha.splitNext _ k hk')))
    refine Eq.trans ?_ (ht ha)
    unfold atPlace
    refine congrArg (row (R := Separated.Quotient Z M) (J := J) π T) (funext fun j => congrArg (Magnetic.Germ.sample Z M)
      (funext fun z => ?_))
    exact unblocked K hk (chart o u x z) j n he h hb

include hx h₀ he ht hc in
theorem refined (L : F.Quantity o ℕ) (hl : L.weight = Weight.one)
    (hr : Refines u x Z M π H N L) {a : Family × Sphere} (ha : SoundAt F N F.bound a) :
    atPlace u x Z M π T
      (F.refined N.finer (F.finer N.finer).val (F.opened E₀ K hk N.depth) L hl) a = H a.1 a.2 := by
  have h {z : Family × Sphere} (hz : Opens F F.bound N.depth z) :=
    opened Z M π T K hk hx h₀ he ht hc ha.bound hz
  have hw := opened_weight he K hk N.depth
  by_cases hb : F.touched (tag a) = 0
  · refine Eq.trans ?_ (h (ha.untouched hb))
    unfold atPlace
    refine congrArg (row (R := Separated.Quotient Z M) (J := J) π T) (funext fun j => congrArg (Magnetic.Germ.sample Z M)
      (funext fun z => ?_))
    exact unchanged_form L hl hw ha (chart o u x z) j hb
  rw [changed L hl hw ha hx h₀ Z M π T hb,hr ha hb]
  exact congrArg (_ * ·) (h (ha.changed hb))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
