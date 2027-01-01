module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Segment

/-! Both the joint and the disconnected arm can be read after
moving the new sphere to the origin and normalizing its radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open Flow.Room (Proper Terminal tag focus place_focus place_join place_arm)
open Mark (Trace datum datum_analytic)

variable {κ τ J : Type} {F : Frame κ}

/-- Only use the change of origin on actual admissible diagrams. -/
def Moved (F : Frame κ) (R : Family → J) : Prop :=
  ∀ (g : Sphere), (∃ n : ℤ, g.2.val = F.period^n) → ∀ w v,
    Proper F w → Proper F v → Magnetic.Placement.place g.1 g.2 w = v → R v = R w

private theorem vacant_join (w : Family) : join vacant w = w := by
  have cast {m n : ℕ} (h : m = n) (f : Fin n → Item) :
      (⟨m,f ∘ Fin.cast h⟩ : Family) = ⟨n,f⟩ := by subst m; rfl
  rw [join,vacant,Fin.elim0_append]
  exact cast (Nat.zero_add _) _

section

open Module

variable {o : F.Tables} {r : ℕ}
    (S : F.Quantity o (Fin F.ends.count × Fin r)) (hs : S.weight = Weight.one)

variable {u : Wide} {x : (Fin r → ℝ) → Table.Map F.Tone}
    (Z : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)

theorem insert_sum (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (a : Frame.Place r) (μ : Dual ℝ (Separated.Quotient Z M)) :
    HasSum (fun n => μ (sample Z M (fun z => (1/2:ℝ)^n *
      scalar o u x (integrand S hs) (a,n) z)))
      (μ (read o u x Z M (F.insert S hs) a)) :=
  terms Z M hx h₀ (integrand S hs) (c := F.placed r) rfl a μ

end

variable {u : Wide} {q : ℝ} (h : Slot.Room F q u (F.ratio.val^3)) (p : Slot.Placement F q)
    {a : Family × Sphere}

include h p in
theorem focused {R : Family → J} (hm : Moved F R) (ha : Terminal F F.bound a)
    (n : ℕ) (i : Fin F.ends.count) :
    R (join a.1 (F.limb i (tag a,n))) =
      R (join (focus a.2 a.1) (Slot.arm F n (F.lowWord i))) ∧
    R (F.limb i (tag a,n)) = R (join vacant (Slot.arm F n (F.lowWord i))) := by
  have hw := Slot.valid_arm h.fit h.upper (p.localWord i) h.lower n
  have hv := ha.clear.remote
  rw [vacant_join]
  refine ⟨hm a.2 ha.clear.power _ _ ⟨hv.join h.fit h.upper hw,Slot.tuned_join F hv.tuned hw.2.1⟩
    (ha.joined i n) ?_,hm a.2 ha.clear.power _ _ ⟨hw.1,hw.2.1⟩ (ha.limb i n) (place_arm a.2 F n i)⟩
  rw [place_join,place_focus,place_arm]
  rfl

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Family → ℝ}
    {s : F.Solvable τ N r o V} {S : (τ → ℝ) →L[ℝ] κ → ℝ}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (Z : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)

local notation "R₀" => Trace.diagram (Trace.jet Z M) o u x

include hx h₀ in
set_option maxHeartbeats 900000 in
theorem sphere_term (hS : s.spread = Frame.array S) (hm : Moved F R₀)
    (ha : Terminal F F.bound a) (j : Fin r) (n : ℕ) :
    sample Z M (fun z => (1/2:ℝ)^n * scalar o u x (integrand (F.charge s.column rfl) rfl)
      ((a.1,a.2,j),n) z) =
    direct s h p S x Z M (focus a.2 a.1) n j - R₀ a.1 * direct s h p S x Z M vacant n j := by
  let b i := F.limb i (tag a,n)
  let c i := join a.1 (b i)
  let f := mixed s u x n j
  have he (z) : (1/2:ℝ)^n * scalar o u x (integrand (F.charge s.column rfl) rfl)
      ((a.1,a.2,j),n) z = f c z - datum o u x a.1 z * f b z :=
    integrand_form (F.charge s.column rfl) rfl ha (chart o u x z) j n
  have hb := mixed_analytic s hx h₀ n j b
  have hc := mixed_analytic s hx h₀ n j c
  have hw := datum_analytic o u hx a.1
  have ht := focused h p hm ha n
  simp only [he]
  refine (Slot.Grid.sub Z M (g := fun z => datum o u x a.1 z * mixed s u x n j b z) hc (hw.mul hb)).trans ?_
  rw [sample_mul Z M hw hb,
    mixed_direct hx h₀ Z M h p hS _ n j c (fun i => (ht i).1),
    mixed_direct hx h₀ Z M h p hS _ n j b (fun i => (ht i).2)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
