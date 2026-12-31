module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Printed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Pointwise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Words

/-! The actual short experiment and the stationary printed book need
agree only on each fixed separated word. All graph signs and all
calibrated inverses are then recovered on the very same visited path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset Filter WordJet PowerSeries Network Magnetic.Word.Geometry Meet
open Network.Flow.Mark (Book)
open UniqueCFT.Rigidity.Arc (complexSeries)
open scoped Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]
    {A X ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {l : Filter ℕ} {D : Module.Basis ι ℝ X}
    {p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ}
    {U : ℤ → Reference.Expansion ℕ A X}
    {f : ι → MvPowerSeries ι ℝ}
    {F : Flow.Frame κ} {b : Book κ} {ε : ℝ} {β : ℝ}
    {T : ℕ → List Signal.Mark → Panel A}
    {G : Arm.Rate} {C H : ℝ} {d : ℕ → ℝ} {N : ℕ → ℕ} {r : ℕ → F.Tone → ℝ}

local notation "J" => MvPowerSeries ι ℝ

set_option maxHeartbeats 1600000 in
theorem result (h : Selection.Layer.Word.Limits l D U p)
    (hf : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hstep : ∀ j x, p (j+1) x = MvPowerSeries.subst (Letter.step f) (p j x))
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val) (hm : Margin ε b.inner b.outer)
    {L : Flow.Mark.Space J →ₗ[J] J} {V : Module.End J (κ → J)} {R : Flow.Family → J}
    {Z : F.Tone → J} (hR : b.Printed L V F R)
    (hZ : ∀ t : F.Tone, algebraMap ℝ J (Layer.load F β t) * Z t = R t.val.val)
    (hV : ∀ k (t : F.Tone) (i : Diagram.Chain (Contact.form t)), ∀ j < (Contact.form t).2.2 i + 1,
      (b.matrixAt L F (scene t) i j).map (reduce f k) *
        (Matrix.of (Book.entry V)).map (reduce f k) = 1)
    (hd : Tendsto d l atTop) (hN : Tendsto N l atTop)
    (hs : Arm.Stage l F d N (Short.read b.unit b.base b.left b.right (sample T U)) r G C H)
    (ht : ∀ (a : Terminal.Arc ι), IsLocalHom a → ∀ ρ, Realizes ρ a → ∀ k,
      (∀ i, ∀ m ≤ k, coeff m (a (complexSeries ι (f i))) = 0) →
      ∀ (t : F.Tone) (w : Multiset (Cut.Atom (Contact.form t))),
        Safe F.ratio.val ε (scene t) w →
        Reaches (p 0) a k (fun j => T j
          (Short.code b.unit (Signal.step F j) F.period F.ratio.val (scene t) w))
          (arcMap a (wordAt t b L w))) :
    Compares l F β D (fun i => complexSeries ι (f i))
      (Short.read b.unit b.base b.left b.right (sample T U))
      (fun t => complexSeries ι (Z t)) := by
  refine compares (U := fun i => complexSeries ι (f i)) (P := fun t => complexSeries ι (Z t)) (b := D) (β := β) hs hd hN fun a ha v hv hr k hk t => ?_
  obtain ⟨ρ,hρ⟩ := real_arc ha hr
  have he : PowerSeries.C (Complex.ofReal (Layer.load F β t)) * a (complexSeries ι (Z t)) =
      arcMap a (R t.val.val) := by
    rw [← hZ t,map_mul,arcMap_const]
    rfl
  rw [he]
  refine printed (l := atTop.curry l) (φ := arcMap a) (b := b) (k := k) t (g := fun s : ℕ × ℕ => Short.ordinary b.unit (sample T U) s.2 s.1 t)
    hv (arcMap_const a) hA hB hm hR (fun i j hj => right_project ha hk (hV k t i j hj))
    (fun s w => sample_graded T U s.2 s.1 _) ?_
  exact fun w hw => sample_limit (T := T) (w := fun j => Short.code b.unit (Signal.step F j) F.period F.ratio.val (scene t) w) h hv ha hr hf hstep hk (ht a ha ρ hρ k hk t w hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
